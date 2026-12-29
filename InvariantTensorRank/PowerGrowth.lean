module

public import InvariantTensorRank.Power
public import InvariantTensorRank.Contraction

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Filter
open scoped Topology Classical

namespace Word

theorem taylor_scalar_ne_zero {A : Type*} [Fintype A] (K : Type*) [Field K] [CharZero K]
    (m : ℕ) {n : ℕ} (w : Fin n → A) :
    ((↑((m+n).choose n) : K) * (full A K n).coeff (counts w)) ≠ 0 := by
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') ?_
  unfold full
  rw [symm_coeff (p := fun _ : Fin n → A => (1:K)) (fun _ _ => rfl),mul_one]
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨w,by simp⟩)

end Word

namespace Tensor

/-- The infimum used in the definition is also the limit over all positive powers. -/
theorem tendsto_rootRank {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {I : ι → Type*} [∀ i, Fintype (I i)] (X : (∀ i, I i) → K) :
    Tendsto (rootRank X) atTop (𝓝 (asymptoticRank X)) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun n => hb.trans_le
    (ciInf_le (root_bdd X) n)), fun b hb => ?_⟩
  have ha := asymptotic_nonneg X
  have hb' : 0 < b := ha.trans_lt hb
  by_cases hx : X = 0
  · refine Eventually.of_forall fun n => ?_
    apply (pow_lt_pow_iff_left₀ (root_nonneg _ _) hb'.le (Nat.succ_ne_zero n)).mp
    rw [rootRank,Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero n)]
    refine (Nat.cast_le.mpr (rank_power X _)).trans_lt ?_
    rw [(rank_zero_iff _).mpr hx,zero_pow (Nat.succ_ne_zero _),Nat.cast_zero]
    positivity
  obtain ⟨z,hz,hzb⟩ := exists_between hb
  have h1 := (one_le_asymptotic hx).trans hz.le
  have hz' : 0 < z := zero_lt_one.trans_le h1
  obtain ⟨C,_,hC⟩ := geometric X h1 hz
  have hr := (one_lt_div hz').mpr hzb
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C hr
  filter_upwards [eventually_ge_atTop k] with n hn
  apply (pow_lt_pow_iff_left₀ (root_nonneg _ _) hb'.le (Nat.succ_ne_zero n)).mp
  rw [rootRank,Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero n)]
  refine (hC (n+1)).trans_lt ?_
  have h := hk.trans_le (pow_le_pow_right₀ hr.le (hn.trans (Nat.le_succ n)))
  rw [div_pow] at h
  exact (lt_div_iff₀ (by positivity)).mp h

end Tensor
end InvariantTensorRank
