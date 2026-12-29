module

public import InvariantTensorRank.Sparse

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor Word Requests
open scoped Classical

universe u v
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

/-- The relative comparison is uniform in the field and in all contents. -/
theorem relative {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (K : Type u) [Field K] [CharZero K] (N : ℕ), N₀ ≤ N →
      ∀ (p : ∀ i, Sym (I i) N) (X : (∀ i, Content (p i)) → K), contentInvariant p X →
        (rank X : ℝ) ≤ asymptoticRank X ^ (1 + ε) := by
  let k := Fintype.card ι
  let η := ε / (2*k)
  have hk : 0 < k := Fintype.card_pos
  have hη : 0 < η := by unfold η; positivity
  have he : (k : ℝ) * (η+η) = ε := by unfold η; field_simp; ring
  let D := ∑ i, Fintype.card (I i)
  have hd (i : ι) : Fintype.card (I i) ≤ D :=
    Finset.single_le_sum (f := fun i => Fintype.card (I i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hD : 0 < D := Fintype.card_pos.trans_le (hd (Classical.arbitrary ι))
  let B := 2^k * D
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨C,hC,hg⟩ := graph_control.{u} ι (∀ i, I i) hη
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt
    ((2 : ℝ)^cost (Fintype.card (∀ i, I i)) B * C)
    (Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hη)
  let T := B * (4*D) * 2^t
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨N₀,hN₀⟩ := dense.{u} I (show 0 < (↑(2*T : ℕ) : ℝ)⁻¹ by positivity) hε
  refine ⟨max T N₀,fun K _ _ N hN p X hX => ?_⟩
  by_cases h0 : X = 0
  · rw [(rank_zero_iff X).mpr h0,Nat.cast_zero]
    exact Real.rpow_nonneg (asymptotic_nonneg X) _
  obtain ⟨r,hr,hr'⟩ := exists_nat_pow_near (one_le_asymptotic h0) (show (1 : ℝ) < 2 by norm_num)
  by_cases h : T * (r+1) ≤ N
  · exact sparse hη hε he hC (fun z => hg K (fun a i => a i ≠ z i)) ht.le hb
      (fun i => Nat.mul_le_mul_left _ (hd i)) h hX h0 hr'
  apply hN₀ K N ((le_max_right _ _).trans hN) p X hX
  have h' := dense_threshold hT ((le_max_left _ _).trans hN) (lt_of_not_ge h)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h').trans ?_
  rwa [Real.rpow_natCast]

/-- The same estimate holds before injective changes of coordinates. -/
theorem relative_subspaces {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (K : Type u) [Field K] [CharZero K] (N : ℕ), N₀ ≤ N →
      ∀ (p : ∀ i, Sym (I i) N) (B : ι → Type v) [∀ i, Fintype (B i)] (X : (∀ i, B i) → K)
        (L : ∀ i, (B i → K) →ₗ[K] (Content (p i) → K)), (∀ i, Function.Injective (L i)) →
        contentInvariant p (induce X L) → (rank X : ℝ) ≤ asymptoticRank X ^ (1 + ε) := by
  obtain ⟨N₀,h⟩ := relative.{u} I hε
  exact ⟨N₀,fun K _ _ N hN p _ _ X L => subspace_transfer p (h K N hN p) X L⟩

end InvariantTensorRank
