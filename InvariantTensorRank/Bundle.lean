module

public import InvariantTensorRank.Content
public import InvariantTensorRank.Mixed

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {K ι J : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {I : J → ι → Type*} [∀ j i, Fintype (I j i)]

/-- A product with arbitrary multiplicity for each type. -/
def bundle (X : ∀ j, (∀ i, I j i) → K) (n : J → ℕ) :
    (∀ i j, Fin (n j) → I j i) → K :=
  fun x => ∏ j, power (X j) (n j) (fun i => x i j)

theorem rank_bundle (X : ∀ j, (∀ i, I j i) → K) (n : J → ℕ) {D : ℕ}
    (h : ∀ j, rank (X j) ≤ D) : rank (bundle X n) ≤ D ^ ∑ j, n j := by
  let Y (j : J) := pull (power (X j) (n j))
    (J := fun i => ∀ j, Fin (n j) → I j i) (fun _ x => x j)
  refine (rank_pointwise_prod Y).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ => (rank_pull _ _).trans
    ((rank_power _ _).trans (Nat.pow_le_pow_left (h j) _))

theorem bundle_add (X : ∀ j, (∀ i, I j i) → K) (v r : J → ℕ) (p : ℕ) :
    rank (bundle X (fun j => p*v j+r j)) ≤
      rank (power (bundle X v) p) * rank (bundle X r) := by
  let f (i : ι) (x : ∀ j, Fin (p*v j+r j) → I j i) :=
    ((fun (a : Fin p) j (b : Fin (v j)) => x j (Fin.castAdd (r j) (finProdFinEquiv (a,b)))),
     (fun j (t : Fin (r j)) => x j (Fin.natAdd (p*v j) t)))
  refine le_trans (le_of_eq ?_) ((rank_pull (box (power (bundle X v) p) (bundle X r)) f).trans
    (rank_box _ _))
  congr 1
  funext x
  simp only [bundle,power,pull,box,f]
  rw [Finset.prod_comm (f := fun (a : Fin p) j => ∏ b : Fin (v j),
      X j (fun i => x i j (Fin.castAdd (r j) (finProdFinEquiv (a,b))))),← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_add,← Equiv.prod_comp finProdFinEquiv
    (fun t : Fin (p*v j) => X j fun i => x i j (Fin.castAdd (r j) t)),Fintype.prod_prod_type]

theorem bundle_lower (X : ∀ j, (∀ i, I j i) → K) (v r : J → ℕ) (p : ℕ)
    (h : bundle X r ≠ 0) :
    asymptoticRank (power (bundle X v) p) ≤
      asymptoticRank (bundle X (fun j => p*v j+r j)) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  change bundle X r x ≠ 0 at hx
  let f (i : ι) (y : Fin p → ∀ j, Fin (v j) → I j i) :=
    fun j => Fin.append (fun t : Fin (p*v j) => y (finProdFinEquiv.symm t).1 j
      (finProdFinEquiv.symm t).2) (x i j)
  let Y := bundle X (fun j => p*v j+r j)
  have he : pull Y f = bundle X r x • power (bundle X v) p := by
    funext y
    simp only [Y,bundle,power,pull,f,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm, Finset.prod_comm (f := fun (a : Fin p) j => ∏ b : Fin (v j),
      X j (fun i => y i a j b)),← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    congr 1
    rw [← Equiv.prod_comp finProdFinEquiv,Fintype.prod_prod_type]
    simp
  have hle := (asymptotic_smul (pull Y f) (bundle X r x)⁻¹).trans (asymptotic_pull _ _)
  rwa [he,inv_smul_smul₀ hx] at hle

end Tensor

open Tensor
universe u
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

theorem power_control (I : ι → Type*) [∀ i, Fintype (I i)] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, I i) → K) (p : ℕ),
    (rank (power X p) : ℝ) ≤ C * (2 ^ ε) ^ p * asymptoticRank (power X p) := by
  obtain ⟨k,hk⟩ := uniform.{u} I hε
  let D := Fintype.card (∀ i, I i) + 1
  have hD : 1 ≤ (D : ℝ) := by unfold D; norm_cast; omega
  refine ⟨(D : ℝ)^k,one_le_pow₀ hD,fun K _ _ X p => ?_⟩
  have hu : 1 ≤ (2 : ℝ)^ε := Real.one_le_rpow (by norm_num) hε.le
  have ha := asymptotic_nonneg (power X p)
  by_cases hp : k ≤ p
  · have hi : Invariant (power X p) := fun σ x => Equiv.prod_comp σ (fun j => X fun i => x i j)
    have h := hk K p hp _ hi
    rw [Real.rpow_mul_natCast (by norm_num)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD)) ha)
  by_cases hz : power X p = 0
  · rw [(Tensor.rank_zero_iff _).mpr hz,Nat.cast_zero]
    positivity
  have hb : (rank (power X p) : ℝ) ≤ (D : ℝ)^k := by
    have h : rank X ≤ D := (rank_le_card X).trans (Nat.le_succ _)
    exact_mod_cast (rank_power X p).trans
      ((Nat.pow_le_pow_left h p).trans (Nat.pow_le_pow_right (show 0 < D by unfold D;omega)
        (by omega : p ≤ k)))
  exact (hb.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_asymptotic hz))

theorem residual_power_bound {D a : ℝ} (hD : 1 ≤ D) (ha : 1 ≤ a)
    {b M l r : ℕ} (hM : 0 < M) (hm : D ^ b ≤ a ^ M) (hr : M*r ≤ b*l+M^2) :
    D ^ r ≤ D ^ M * a ^ l := by
  have hd : 0 ≤ D := by linarith
  have hp : 0 ≤ a := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hM.ne').mp
  rw [← pow_mul, Nat.mul_comm r]
  refine (pow_le_pow_right₀ hD hr).trans ?_
  rw [pow_add,sq,pow_mul,pow_mul,mul_pow,← pow_mul a,Nat.mul_comm l,pow_mul a,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)


omit [DecidableEq J] in
theorem bundle_blocks (n : J → ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ (p : ℕ) (v : J → Fin (M+1)) (r : J → ℕ),
      n = (fun j => p * (v j).val + r j) ∧ p ≤ ∑ j, n j ∧
      M * ∑ j, r j ≤ Fintype.card J * (∑ j, n j) + M^2 := by
  let l := ∑ j, n j
  by_cases h : 0 < l
  · have hv (j : J) : M * n j / l ≤ M :=
      Nat.div_le_of_le_mul (by
        rw [mul_comm l]
        exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
    obtain ⟨hf,hr⟩ := mixed_rounding n hM h rfl
    exact ⟨l/M, fun j => ⟨_,Nat.lt_succ_of_le (hv j)⟩,
      fun j => n j - l/M*(M*n j/l),funext fun j => (Nat.add_sub_of_le (hf j)).symm,
      Nat.div_le_self _ _,hr⟩
  exact ⟨0,fun _ => 0,n,by simp,Nat.zero_le _,by
    change M * l ≤ Fintype.card J * l + M^2
    simp [show l = 0 by omega]⟩

/-- A uniform mixed-product estimate. Even the factors themselves may
vary with the multiplicities, provided their formats are fixed. -/
theorem bundle_control (I : J → ι → Type*) [∀ j i, Fintype (I j i)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type u) [Field K] [CharZero K]
      (X : ∀ j, (∀ i, I j i) → K) (n : J → ℕ),
      (rank (bundle X n) : ℝ) ≤ C * (2 ^ ε) ^ (∑ j, n j) * asymptoticRank (bundle X n) := by
  classical
  let a := (2 : ℝ) ^ (ε/2)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have ha' : 0 < a := by linarith
  obtain ⟨d,hd⟩ := (Set.finite_range (fun j => Fintype.card (∀ i, I j i))).bddAbove
  let D := d+1
  have hD : 1 ≤ (D : ℝ) := by unfold D; norm_cast; omega
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((D : ℝ) ^ Fintype.card J) ha
  let M := m+1
  have hM : 0 < M := Nat.succ_pos _
  have hpow : (D : ℝ) ^ Fintype.card J ≤ a ^ M := hm.le.trans
    (pow_le_pow_right₀ ha.le (Nat.le_succ _))
  choose B hB hb using fun v : J → Fin (M+1) => power_control.{u}
    (fun i => ∀ j, Fin (v j).val → I j i) (show 0 < ε/2 by positivity)
  obtain ⟨b,hb'⟩ := (Set.finite_range B).bddAbove
  let C := max b 1
  have hC : 1 ≤ C := le_max_right _ _
  refine ⟨C * (D : ℝ)^M,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hD),
    fun K _ _ X n => ?_⟩
  let l := ∑ j, n j
  obtain ⟨p,v,r,en,hp,hr⟩ := bundle_blocks n hM
  let V := fun j => (v j).val
  let W := power (bundle X V) p
  have hupper : rank (bundle X n) ≤ rank W * rank (bundle X r) := by
    rw [en]
    exact bundle_add X V r p
  have hα := asymptotic_nonneg (bundle X n)
  by_cases hz : bundle X r = 0
  · rw [(Tensor.rank_zero_iff _).mpr hz,mul_zero] at hupper
    rw [Nat.eq_zero_of_le_zero hupper,Nat.cast_zero]
    positivity
  have hl : asymptoticRank W ≤ asymptoticRank (bundle X n) := by
    rw [en]
    exact bundle_lower X V r p hz
  have hW : (rank W : ℝ) ≤ C * a ^ l * asymptoticRank (bundle X n) := by
    refine (hb v K (bundle X V) p).trans ?_
    exact mul_le_mul (mul_le_mul ((hb' (Set.mem_range_self v)).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha.le hp) (by positivity) (by positivity)) hl
      (asymptotic_nonneg _) (by positivity)
  have hR : (rank (bundle X r) : ℝ) ≤ (D : ℝ) ^ M * a ^ l := by
    have hu (j : J) : rank (X j) ≤ D :=
      (Tensor.rank_le_card _).trans ((hd (Set.mem_range_self j)).trans (Nat.le_succ _))
    exact le_trans (by exact_mod_cast rank_bundle X r hu)
      (residual_power_bound hD ha.le hM hpow hr)
  have he : (2 : ℝ)^ε = a*a := by
    unfold a
    rw [← Real.rpow_add (by norm_num),add_halves]
  rw [he,mul_pow]
  refine (Nat.cast_le.mpr hupper).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul hW hR (by positivity) (by positivity)).trans_eq (by unfold l; ring)

end InvariantTensorRank
