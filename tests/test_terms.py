"""Unit checks of the term algebra (run: python -m pytest tests, or python tests/test_terms.py)."""
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'symcheck'))
from Crypto.Hash import keccak  # noqa: E402

import symcheck as sc  # noqa: E402
import symdyn as sd  # noqa: E402


def k256(b):
    h = keccak.new(digest_bits=256)
    h.update(b)
    return int.from_bytes(h.digest(), 'big')


def concrete(term, args):
    return sd.evaluate(json.loads(json.dumps(sc.ser(term))), dict(args=args, T=0, owner_addr={}))


def test_solady_erc1155_balance_slot():
    """mstore(0x20, seed); mstore(0x14, owner); mstore(0x00, id); keccak256(0x00, 0x40) equals
    keccak256(abi.encodePacked(id, owner, uint96(seed))), as the same term and as a value."""
    seed = 0x9a31110384e0b0c9
    owner, idv = ('p', 'owner'), ('p', 'id')
    segs = [(0x20, sc.K(seed), 32), (0x14, owner, 32), (0x00, idv, 32)]
    contract_side = sc.kec_of([sc.seg_word(segs, 0), sc.seg_word(segs, 32)], 64)
    words, n = sc.packed_words([(idv, 32), (owner, 20), (sc.K(seed & ((1 << 96) - 1)), 12)])
    assert contract_side == sc.kec_of(words, n)
    real = k256((9).to_bytes(32, 'big') + (0xA11CE).to_bytes(20, 'big') + (seed & ((1 << 96) - 1)).to_bytes(12, 'big'))
    assert concrete(contract_side, {'owner': 0xA11CE, 'id': 9}) == {real}


def test_solady_handover_slot_32_bytes_at_unaligned_offset():
    owner = ('p', 'owner')
    segs = [(0x0c, sc.K(0x389a75e1), 32), (0x00, owner, 32)]
    contract_side = sc.kec_of([sc.seg_word(segs, 0x0c)], 32)
    words, n = sc.packed_words([(owner, 20), (sc.K(0x389a75e1), 12)])
    assert contract_side == sc.kec_of(words, n)
    real = k256((0xB0B).to_bytes(20, 'big') + (0x389a75e1).to_bytes(12, 'big'))
    assert concrete(contract_side, {'owner': 0xB0B}) == {real}


def test_partial_keccak_length():
    words, n = sc.packed_words([(sc.K(0xA11CE), 20)])
    t = sc.kec_of(words, n)
    assert t[0] == 'kecb' and concrete(t, {}) == {k256((0xA11CE).to_bytes(20, 'big'))}


def test_unwritten_memory_is_unknown():
    assert sc.seg_word([(0x00, sc.K(1), 32)], 0x20) is None


def test_mapping_slot_value():
    t = ('kec', (('p', 'who'), sc.K(0)))
    assert concrete(t, {'who': 0xB0B}) == {k256((0xB0B).to_bytes(32, 'big') + (0).to_bytes(32, 'big'))}


def test_may_alias():
    a = ('kec', (('p', 'x'), sc.K(0)))
    b = ('kec', (sc.K(5), sc.K(0)))
    assert sc.may_alias(a, b)                       # x may be 5
    assert not sc.may_alias(b, ('kec', (sc.K(6), sc.K(0))))
    assert not sc.may_alias(a, ('kec', (('p', 'x'), sc.K(1))))  # different mapping


if __name__ == '__main__':
    for name, fn in sorted(globals().items()):
        if name.startswith('test_'):
            fn()
            print('ok', name)
