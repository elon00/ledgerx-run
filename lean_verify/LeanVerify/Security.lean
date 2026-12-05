import LeanVerify.Invariants
namespace LeanVerify
theorem ledgerx_run_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : ledgerx_runMint st amt val = none := by
  simp [ledgerx_runMint, hLock]

theorem ledgerx_run_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * ledgerx_runUnitCostWei) : ledgerx_runMint st amt val = none := by
  unfold ledgerx_runMint
  simp [Nat.not_le_of_lt hUnder]

theorem ledgerx_run_zero_owner_rejected (st : ContractState) :
    ledgerx_runAcceptOwner st 0 = none := by
  simp [ledgerx_runAcceptOwner]
end LeanVerify
