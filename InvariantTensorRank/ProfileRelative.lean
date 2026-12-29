module

public import InvariantTensorRank.GraphComparison

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor Word Requests
open scoped Classical
universe v
namespace Requests
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K} {u : ℕ}

/-- Pass to the unlabelled expansion without changing its support. -/
theorem remove_labels (hs : supportBound p z s c u) (hx : X = ∑ a ∈ s, c a • diagram p z K a) :
    ∃ c' : ((∀ i, I i) → ℕ) → K, supportBound p z s c' u ∧ X = ∑ a ∈ s, c' a • unlabelled p z K a := by
  let c' := fun a : (∀ i, I i) → ℕ => c a * ((∏ v, (a v).factorial : ℕ) : K)
  refine ⟨c',fun a ha => ⟨(hs a ha).1,mul_ne_zero (hs a ha).2
    (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _))⟩,?_⟩
  refine hx.trans (Finset.sum_congr rfl fun a ha => ?_)
  rw [diagram_eq_factor p z K a (hs a ha).1.2.1,← mul_smul]

end Requests

/-- Proof via the dyadic profile. Both the sparse and dense regimes use
thresholds independent of the field and contents. -/
theorem relative_via_profile {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (K : Type v) [Field K] [CharZero K] (n : ℕ), N₀ ≤ n →
      ∀ (p : ∀ i, Sym (I i) n) (X : (∀ i, Content (p i)) → K), contentInvariant p X →
        (rank X : ℝ) ≤ asymptoticRank X ^ (1 + ε) := by
  let k := Fintype.card ι
  let η := ε / (2*k)
  have hk : 0 < k := Fintype.card_pos
  have hη : 0 < η := by unfold η; positivity
  have he : (k : ℝ) * (η+η) = ε := by unfold η; field_simp; ring
  let D := ∑ i, Fintype.card (I i)
  have hD : 0 < D := Fintype.card_pos.trans_le
    (Finset.single_le_sum (f := fun i => Fintype.card (I i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Classical.arbitrary ι)))
  let B := widthCost I
  have hb : 0 < B := widthCost_pos I
  let L := cost (Fintype.card (∀ i, I i)) B
  obtain ⟨C,hC,hg⟩ := profile_characteristic.{v} I (r := 0) (Or.inl rfl) hη
  obtain ⟨t₀,ht₀⟩ := pow_unbounded_of_one_lt ((2 : ℝ)^L * C)
    (Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hη)
  let T := B * (4*D) * 2^t₀
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨N₀,hN₀⟩ := dense.{v} I (show 0 < (↑(2*T : ℕ) : ℝ)⁻¹ by positivity) hε
  refine ⟨max T N₀,fun K _ _ n hn p X hX => ?_⟩
  by_cases h0 : X = 0
  · rw [(rank_zero_iff X).mpr h0,Nat.cast_zero]
    exact Real.rpow_nonneg (asymptotic_nonneg X) _
  have hA := one_le_asymptotic h0
  obtain ⟨r,hr,hr'⟩ := exists_nat_pow_near hA (show (1 : ℝ) < 2 by norm_num)
  by_cases h : T * (r+1) ≤ n
  case neg =>
    apply hN₀ K n ((le_max_right _ _).trans hn) p X hX
    have h' := dense_threshold hT ((le_max_left _ _).trans hn) (lt_of_not_ge h)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h').trans ?_
    rwa [Real.rpow_natCast]
  obtain ⟨z,hz⟩ := frequent p
  obtain ⟨s,c,hs,hx⟩ := expansion p z hX hr'
  have hne : s.Nonempty := by
    by_contra! hh
    exact h0 (by simpa [hh] using hx)
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s (fun m => ∑ j, m j) hne
  let u := ∑ j, a j
  have hs' : supportBound p z s c u :=
    fun m hm => ⟨⟨hmax _ hm,(hs m hm).1.2⟩,(hs m hm).2⟩
  by_cases hu : 0 < u
  case neg =>
    rw [Nat.eq_zero_of_not_pos hu] at hs'
    exact (Nat.cast_le.mpr (empty_rank hs' hx)).trans
      (by rw [Nat.cast_one]; exact Real.one_le_rpow hA (by positivity))
  have hus : u ≤ 4*D*(r+1) := by
    unfold D
    rw [Finset.mul_sum,Finset.sum_mul]
    exact (hs _ ha).1.1
  have hN : B*u*2^t₀ ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hus)).trans
      (le_trans (le_of_eq (by unfold T; ring)) h)
  obtain ⟨t,ht,hlo,hhi,_⟩ := largest_width hb hu hN
  obtain ⟨c',hsc,hxc⟩ := remove_labels hs' hx
  obtain ⟨m,hm,_,hl,_,hR⟩ := hg K n p z s c' X u t hz hsc hne hxc hlo hhi.le
  have hw := width_legs I hlo
  have hy := (unlabelled_lower (fun _ : Fin t => false) hz hsc hxc
    (by simpa using hw) ha).2
  have hv : (2 : ℝ)^(u*t) ≤ asymptoticRank X ^ k :=
    (network_volume K (hs _ ha).1.2.1 t).trans
      (pow_le_pow_left₀ (asymptotic_nonneg _) hy _)
  apply hR.trans
  refine le_trans ?_ (absorb hη he hC hA hu (ht₀.le.trans
    (pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) hη.le) ht)) hv)
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end InvariantTensorRank
