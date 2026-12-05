import LeanVerify.Transitions
namespace LeanVerify
def ledgerx_runSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= ledgerx_runMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
