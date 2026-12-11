// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import "forge-std/Test.sol";
import {Vault} from "../src/Vault.sol";

/// hevm `prove_` specs for Vault. hevm starts every test from the concrete state setUp()
/// leaves; a slot becomes symbolic only when the test vm.store's an argument into it.
/// The `prove_bug_*` tests each forget one slot on purpose: hevm still passes them, and
/// symcheck must flag the forgotten slot as CONCRETE.
contract VaultSpecs is Test {
    address internal constant ALICE = address(0xA11CE); // owner
    address internal constant BOB = address(0xB0B);
    address internal constant CAROL = address(0xCA401);

    bytes32 internal constant OWNER_SLOT = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff74873927;
    uint256 internal constant CONFIG_SLOT = 0x244ccb6263206fec0af9e51f8a009b9457434e2399f5b97de7586fd3fa57c500;
    uint256 internal constant BALANCE_SLOT = 0;
    uint256 internal constant ALLOWANCE_SLOT = 1;
    uint256 internal constant SUPPLY_SLOT = 2;

    Vault internal v;

    function setUp() public {
        v = new Vault(ALICE);
        vm.prank(ALICE);
        v.mint(CAROL, 100);
    }

    function _bal(address who) internal pure returns (bytes32) {
        return keccak256(abi.encode(who, BALANCE_SLOT));
    }

    function _allow(address owner_, address spender) internal pure returns (bytes32) {
        return keccak256(abi.encode(spender, keccak256(abi.encode(owner_, ALLOWANCE_SLOT))));
    }

    function _setConfig(bool paused, uint64 cap) internal {
        vm.store(address(v), bytes32(CONFIG_SLOT), bytes32((uint256(cap) << 8) | (paused ? 1 : 0)));
    }

    // ---- complete specs: every slot the call reads is symbolic ----

    function prove_transfer(uint256 fromBal, uint256 toBal, uint256 amount, bool paused, uint64 cap) public {
        vm.store(address(v), _bal(CAROL), bytes32(fromBal));
        vm.store(address(v), _bal(BOB), bytes32(toBal));
        _setConfig(paused, cap);
        vm.prank(CAROL);
        (bool ok,) = address(v).call(abi.encodeCall(Vault.transfer, (BOB, amount)));
        assert(ok == (!paused && amount <= fromBal && toBal + amount >= toBal));
    }

    function prove_mint(address ownerW, uint256 supply, uint256 bal, uint256 amount, uint64 cap) public {
        vm.store(address(v), OWNER_SLOT, bytes32(uint256(uint160(ownerW))));
        vm.store(address(v), bytes32(SUPPLY_SLOT), bytes32(supply));
        vm.store(address(v), _bal(BOB), bytes32(bal));
        _setConfig(false, cap);
        vm.assume(bal <= supply);
        vm.prank(ALICE);
        (bool ok,) = address(v).call(abi.encodeCall(Vault.mint, (BOB, amount)));
        if (ok) assert(v.totalSupply() == supply + amount);
    }

    // ---- deliberately incomplete specs (hevm passes them; symcheck must flag them) ----

    /// Forgets balanceOf[BOB] (and the paused flag): the receiver's balance is the setUp value 0
    /// in every path.
    function prove_bug_transfer_forgotReceiver(uint256 fromBal, uint256 amount) public {
        vm.store(address(v), _bal(CAROL), bytes32(fromBal));
        vm.prank(CAROL);
        (bool ok,) = address(v).call(abi.encodeCall(Vault.transfer, (BOB, amount)));
        assert(ok == (amount <= fromBal));
    }

    /// Forgets the allowance (and the paused flag): it is the setUp value 0, so only amount == 0
    /// is ever explored.
    function prove_bug_transferFrom_forgotAllowance(uint256 fromBal, uint256 toBal, uint256 amount) public {
        vm.store(address(v), _bal(CAROL), bytes32(fromBal));
        vm.store(address(v), _bal(BOB), bytes32(toBal));
        vm.prank(BOB);
        (bool ok,) = address(v).call(abi.encodeCall(Vault.transferFrom, (CAROL, BOB, amount)));
        if (ok) assert(v.balanceOf(CAROL) == fromBal - amount);
    }

    /// Forgets the owner (assembly slot), the supply and the cap: only owner == ALICE,
    /// supply == 100 and cap == 1_000_000 are explored.
    function prove_bug_mint_forgotOwnerAndSupply(uint256 bal, uint256 amount) public {
        vm.store(address(v), _bal(BOB), bytes32(bal));
        vm.prank(ALICE);
        (bool ok,) = address(v).call(abi.encodeCall(Vault.mint, (BOB, amount)));
        if (ok) assert(v.balanceOf(BOB) == bal + amount);
    }
}
