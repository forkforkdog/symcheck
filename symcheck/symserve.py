"""Development server: load Slither once, then rerun symcheck (reloaded) per request.

  symserve.py <same args as symcheck.py without --match/--json> --fifo /path/req
  echo "MATCH OUTFILE [--max-ops N]" > /path/req
"""
import importlib
import io
import os
import sys
import time
import contextlib
import traceback

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import symcheck  # noqa: E402


def main():
    argv = sys.argv[1:]
    fifo = argv[argv.index('--fifo') + 1]
    del argv[argv.index('--fifo'):argv.index('--fifo') + 2]
    if not os.path.exists(fifo):
        os.mkfifo(fifo)
    t0 = time.time()
    sl = symcheck.load_slither(symcheck.parse_args(argv))
    print('loaded in %.0fs' % (time.time() - t0), flush=True)
    while True:
        with open(fifo) as fh:
            reqs = [l.split() for l in fh if l.strip()]
        for req in reqs:
            match, out = req[0], req[1]
            extra = req[2:]
            try:
                importlib.reload(symcheck)
                a = symcheck.parse_args(argv + ['--match', match, '--json', out + '.json'] + extra)
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
                    symcheck.run(sl, a)
                open(out, 'w').write(buf.getvalue())
            except Exception:
                open(out, 'w').write(traceback.format_exc())
            open(out + '.done', 'w').write('done\n')
            print('served', match, flush=True)


if __name__ == '__main__':
    symcheck.in_big_stack(main)
