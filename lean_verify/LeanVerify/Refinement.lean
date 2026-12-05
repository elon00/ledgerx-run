import LeanVerify.Correctness
namespace LeanVerify
def ledgerx_runInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (ledgerx_runMint ledgerx_runInit 2 (2 * ledgerx_runUnitCostWei)).isSome = true := by decide
example : ledgerx_runMint { ledgerx_runInit with locked := 2 } 1 ledgerx_runUnitCostWei = none := by decide
example : ledgerx_runAcceptOwner ledgerx_runInit 0 = none := by decide
end LeanVerify
