// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

/// A small token with the storage patterns symcheck has to follow: plain mappings, a nested
/// mapping, an owner slot read in assembly (Solady style), and an ERC-7201 namespace.
contract Vault {
    // keccak256(abi.encode(uint256(keccak256("example.vault.config")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 internal constant CONFIG_SLOT = 0x244ccb6263206fec0af9e51f8a009b9457434e2399f5b97de7586fd3fa57c500;
    bytes32 internal constant OWNER_SLOT = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff74873927;

    struct Config {
        bool paused;
        uint64 mintCap;
    }

    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;

    constructor(address owner_) {
        assembly {
            sstore(OWNER_SLOT, owner_)
        }
        _config().mintCap = 1_000_000;
    }

    function _config() internal pure returns (Config storage c) {
        assembly {
            c.slot := CONFIG_SLOT
        }
    }

    function owner() public view returns (address o) {
        assembly {
            o := sload(OWNER_SLOT)
        }
    }

    modifier onlyOwner() {
        assembly {
            if iszero(eq(caller(), sload(OWNER_SLOT))) { revert(0, 0) }
        }
        _;
    }

    function paused() external view returns (bool) {
        return _config().paused;
    }

    function setPaused(bool p) external onlyOwner {
        _config().paused = p;
    }

    function mint(address to, uint256 amount) external onlyOwner {
        Config storage c = _config();
        require(totalSupply + amount <= c.mintCap, "cap");
        totalSupply += amount;
        balanceOf[to] += amount;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        require(!_config().paused, "paused");
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        require(!_config().paused, "paused");
        allowance[from][msg.sender] -= amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}
