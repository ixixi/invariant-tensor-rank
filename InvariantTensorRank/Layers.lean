module

public import InvariantTensorRank.Small
public import InvariantTensorRank.Flag

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor Word Requests
open scoped Classical

universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

omit [Nonempty ι] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (I i)] in
theorem layer_small {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, ∀ r ≥ k, 2 * ((r:ℝ)+2) * layerSize I (r+1) ≤ ((2:ℝ)^r)^η := by
  let d := Fintype.card (∀ i, I i)
  let A := ∑ i, 4 * Fintype.card (I i)
  let v := (2:ℝ)^η
  have hv : 1 < v := Real.one_lt_rpow (by norm_num) hη
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt (2*d+2) hv).eventually
    (gt_mem_nhds (show (0:ℝ) < (v^2)⁻¹ by positivity))
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max A k,fun r hr => ?_⟩
  obtain ⟨hA,hk'⟩ := max_le_iff.mp hr
  have h := (div_lt_iff₀ (show 0 < v ^ (r+2) by positivity)).mp (hk (r+2) (by omega))
  rw [pow_add v, mul_comm _ (v^2), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h
  have ht : A * (r+1) + 1 ≤ (r+2)^2 := by nlinarith
  have hl : layerSize I (r+1) ≤ (r+2)^(2*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ht _
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (r:ℝ) η,Real.rpow_mul_natCast (by norm_num)]
  refine le_trans ?_ h.le
  rw [pow_add]
  push_cast
  rw [mul_comm _ ((_ + 2 : ℝ)^2)]
  exact mul_le_mul (by nlinarith) (by exact_mod_cast hl) (by positivity) (by positivity)

omit [Nonempty ι] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (I i)] in
theorem layer_cost {η ε : ℝ} (hη : 0 < η) (h1 : η ≤ 1) (he : 4*η ≤ ε)
    (r : ℕ) (h : 2 * ((r:ℝ)+2) * layerSize I (r+1) ≤ ((2:ℝ)^r)^η) :
    ((r:ℝ)+2) * (layerSize I (r+1) *
      ((layerSize I (r+1) : ℝ) * (2:ℝ)^(r+1))^(1+η)) ≤ ((2:ℝ)^r)^(1+ε) := by
  let x := (2:ℝ)^r
  let y := (layerSize I (r+1) : ℝ)
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hy : 0 ≤ y := by positivity
  have ha : ((r:ℝ)+2) * y ≤ x^η := by change _ ≤ x^η at h; unfold y; nlinarith
  have hb : y * (2:ℝ)^(r+1) ≤ x^(1+η) := by
    rw [Real.rpow_add (by positivity),Real.rpow_one,pow_succ]
    change y * (x*2) ≤ _
    rw [show y*(x*2)=x*(2*y) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  rw [← mul_assoc]
  refine (mul_le_mul ha (Real.rpow_le_rpow (by positivity) hb (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_mul (by positivity),← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)

def stage (k r : ℕ) := if r < k then 0 else r+1

theorem common_layers {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ k : ℕ, ∀ N ≥ N₀, ∀ (p : ∀ i, Sym (I i) N),
      ∃ S : ℕ → Finset ((∀ i, Content (p i)) → ℚ), Monotone S ∧
        (∀ j, ∀ y ∈ S j, rank y = 1) ∧
        (∀ r, ((S (stage k r)).card : ℝ) ≤ ((2:ℝ)^r)^(1+ε)) ∧
        ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Content (p i)) → K),
          contentInvariant p X → ∀ r : ℕ, asymptoticRank X < 2^(r+1) →
            X ∈ rationalSpan K (S (stage k r)) := by
  let η := min (ε/4) 1
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨k,hk⟩ := layer_small I hη
  obtain ⟨l,hl⟩ := relative.{0} I hη
  obtain ⟨b,hb⟩ := bounded_constant.{u} I k
  refine ⟨max l b,k,fun N hN p => ?_⟩
  obtain ⟨hlN,hbN⟩ := max_le_iff.mp hN
  let V := ∀ i, Content (p i)
  let F := fun _ : V => (1:ℚ)
  have hF : rank F = 1 := by
    have hne : F ≠ 0 := fun h =>
      one_ne_zero (α := ℚ) (congrFun h (fun i => ⟨rep (p i),profile_rep _⟩))
    exact le_antisymm (rank_le ⟨fun _ => 1,fun _ _ _ => 1,fun _ => by simp [F]⟩)
      (Nat.one_le_iff_ne_zero.mpr (mt (rank_zero_iff _).mp hne))
  have get (j : ℕ) : ∃ T : Finset (V → ℚ),
      (T.card : ℝ) ≤ layerSize I j * ((layerSize I j : ℝ) * (2:ℝ)^j)^(1+η) ∧
      (∀ y ∈ T, rank y = 1) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (X : V → K), X ∈ smallSet p K j →
        X ∈ rationalSpan K T := by
    obtain ⟨r,t,A,hr,ha,he⟩ := small_rows.{u} p j
    have h (a) : (rank (A a) : ℝ) ≤ ((layerSize I j : ℝ) * (2:ℝ)^j)^(1+η) :=
      (hl ℚ N hlN p _ (ha a).1).trans
        (Real.rpow_le_rpow (asymptotic_nonneg _) (ha a).2 (by positivity))
    obtain ⟨T,hT,h1,hs⟩ := row_cover.{u} A h
    refine ⟨T,hT.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)),
      h1,fun K _ _ X hX => ?_⟩
    have hx : X = ∑ a, X (t a) • (algebraMap ℚ K ∘ A a) := by
      funext x
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply] using he K X hX x
    rw [hx]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hs K a)
  choose T hT hp hg using get
  let U := fun j : ℕ => if j = 0 then ({F} : Finset (V → ℚ)) else T j
  let S := fun j : ℕ => (Finset.range (j+1)).biUnion U
  have mono : Monotone S := fun _ _ h => Finset.biUnion_subset_biUnion_of_subset_left U
    (Finset.range_mono (Nat.succ_le_succ h))
  have sub (j : ℕ) : U j ⊆ S j := fun _ hy =>
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_self _),hy⟩
  have hs0 : S 0 = {F} := by simp [S,U]
  refine ⟨S,mono,?_,?_,?_⟩
  · intro j y hy
    obtain ⟨a,_,hy⟩ := Finset.mem_biUnion.mp hy
    by_cases ha : a = 0
    · rw [show y = F by simpa [U,ha] using hy]
      exact hF
    exact hp a y (by simpa [U,ha] using hy)
  · intro r
    unfold stage
    split_ifs with hr
    · rw [hs0,Finset.card_singleton,Nat.cast_one]
      exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
    refine le_trans ?_ (layer_cost I hη (min_le_right _ _) (by have h := min_le_left (ε/4) (1:ℝ); unfold η; linarith)
      r (hk r (le_of_not_gt hr)))
    have hU (j) (hj : j ∈ Finset.range (r+1+1)) :
        ((U j).card : ℝ) ≤ layerSize I (r+1) * ((layerSize I (r+1) : ℝ) * (2:ℝ)^(r+1))^(1+η) := by
      by_cases h : j = 0
      · simp only [U,h,ite_true,Finset.card_singleton,Nat.cast_one]
        have hP : 1 ≤ (layerSize I (r+1) : ℝ) := by
          exact_mod_cast (one_le_pow₀ (Nat.succ_pos _) : 1 ≤ layerSize I (r+1))
        exact one_le_mul_of_one_le_of_one_le hP (Real.one_le_rpow
          (one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ (by norm_num))) (by positivity))
      have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hP : (layerSize I j : ℝ) ≤ layerSize I (r+1) :=
        Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _) _)
      rw [show U j = T j by simp [U,h]]
      exact (hT j).trans (mul_le_mul hP (Real.rpow_le_rpow (by positivity)
        (mul_le_mul hP (pow_le_pow_right₀ (by norm_num) hle) (by positivity) (by positivity))
          (by positivity)) (by positivity) (by positivity))
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    simpa only [nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,
      one_add_one_eq_two] using (Finset.sum_le_card_nsmul _ _ _ hU)
  · intro K _ _ X hX r hr
    unfold stage
    split_ifs with h
    · obtain ⟨a,rfl⟩ := hb N hbN p K X hX (hr.trans_le (pow_le_pow_right₀ (by norm_num) h))
      rw [hs0]
      have he : (fun _ : V => a) = a • (algebraMap ℚ K ∘ F) := by ext; simp [F]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F,Finset.mem_singleton_self _,rfl⟩)
    exact rationalSpan_mono K (show T (r+1) ⊆ S (r+1) from by simpa [U] using sub (r+1))
      (hg (r+1) K X ⟨hX,hr⟩)

end InvariantTensorRank
