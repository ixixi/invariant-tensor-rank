module

public import InvariantTensorRank.Layers

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor Word
open scoped Classical

universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type} [∀ i, Fintype (I i)]

def nearPrefix (B : OrderedBasis I) (q : ℕ) (δ : ℝ) {K : Type*} [Field K] [CharZero K]
    (X : (∀ i, I i) → K) : Prop :=
  ∃ m : ℕ, X ∈ rationalSpan K (initial B m) ∧ rank X ≤ m ∧
    (m:ℝ) ≤ q * asymptoticRank X ^ (1+δ)

theorem initial_card (B : OrderedBasis I) (m : ℕ) : (initial B m).card ≤ m := by
  refine Finset.card_image_le.trans ?_
  apply le_trans _ (Finset.card_range m).le
  exact Finset.card_le_card_of_injOn Fin.val (fun _ hi =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn

theorem ordered_from_layers {δ : ℝ} (hδ : 0 < δ) (k q : ℕ)
    (S : ℕ → Finset ((∀ i, I i) → ℚ)) (hm : Monotone S)
    (hp : ∀ j, ∀ y ∈ S j, rank y = 1)
    (hc : ∀ r, ((S (stage k r)).card : ℝ) ≤ q * ((2:ℝ)^r)^(1+δ)) :
    ∃ B : OrderedBasis I, (∀ j, rank (B j) = 1) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, I i) → K),
        (∀ r : ℕ, asymptoticRank X < 2^(r+1) → X ∈ rationalSpan K (S (stage k r))) →
        nearPrefix B q δ X := by
  let d := Fintype.card (∀ i, I i)
  obtain ⟨B,hB,he⟩ := ordered_basis.{u} S hm hp d
  refine ⟨B,hB,fun K _ _ X h => ?_⟩
  by_cases h0 : X = 0
  · subst X
    refine ⟨0,Submodule.zero_mem _,(rank_zero_iff _).mpr rfl |>.le,?_⟩
    rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (asymptotic_nonneg _) _)
  obtain ⟨r,hr,hr'⟩ := exists_nat_pow_near (one_le_asymptotic h0) (show (1:ℝ) < 2 by norm_num)
  have hrd : r < d := by
    have hu : (2:ℝ)^r ≤ d :=
      hr.trans ((asymptotic_le_rank _).trans (Nat.cast_le.mpr (rank_le_card X)))
    exact Nat.lt_two_pow_self.trans_le (by exact_mod_cast hu)
  have hj : stage k r ≤ d := by unfold stage; split <;> omega
  have hx := he _ hj K (h r hr')
  refine ⟨(S (stage k r)).card,hx,(rank_in_span _ _ ?_ hx).trans (initial_card _ _),
    (hc r).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hr (by positivity)) (by positivity))⟩
  intro Y hY
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hY
  exact hB j

def decays (δ : ℕ → ℝ) : Prop :=
  (∀ n, 0 < δ n) ∧ ∀ ε : ℝ, 0 < ε → ∃ l, ∀ n ≥ l, δ n ≤ ε

theorem diagonal_rate (P : ℕ → ℝ → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ l, ∀ n ≥ l, P n ε) :
    ∃ δ : ℕ → ℝ, decays δ ∧ ∃ l, ∀ n ≥ l, P n (δ n) := by
  let e := fun r : ℕ => 1 / ((r:ℝ)+1)
  choose k hk using fun r => h (e r) (by unfold e; positivity)
  let t := fun n => Nat.findGreatest (fun r => k r ≤ n) n
  refine ⟨fun n => e (t n),⟨fun n => by unfold e; positivity,fun ε hε => ?_⟩,
    k 0,fun n hn => hk _ _ (Nat.findGreatest_spec (P := fun r => k r ≤ n) (Nat.zero_le _) hn)⟩
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt hε
  refine ⟨max r (k r),fun n hn => ?_⟩
  obtain ⟨hrn,hkn⟩ := max_le_iff.mp hn
  have ht : r ≤ t n := Nat.le_findGreatest hrn hkn
  exact (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr ht) (1:ℝ))).trans hr.le

variable [Nonempty ι] (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)]

/-- The same ordered rational basis works for every field, input and threshold.
The exponent sequence is fixed before all these choices. -/
theorem ordered_content :
    ∃ δ : ℕ → ℝ, decays δ ∧ ∃ l, ∀ n ≥ l, ∀ p : ∀ i, Sym (I i) n,
      ∃ B : OrderedBasis (fun i => Content (p i)), (∀ j, rank (B j) = 1) ∧
        ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Content (p i)) → K),
          contentInvariant p X → nearPrefix B 1 (δ n) X := by
  refine diagonal_rate (fun n ε => ∀ p : ∀ i, Sym (I i) n,
    ∃ B : OrderedBasis (fun i => Content (p i)), (∀ j, rank (B j) = 1) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Content (p i)) → K),
        contentInvariant p X → nearPrefix B 1 ε X) ?_
  intro ε hε
  obtain ⟨l,k,h⟩ := common_layers.{u} I hε
  refine ⟨l,fun n hn p => ?_⟩
  obtain ⟨S,hm,hp,hc,hs⟩ := h n hn p
  obtain ⟨B,hB,he⟩ := ordered_from_layers.{u} hε k 1 S hm hp (by simpa using hc)
  exact ⟨B,hB,fun K _ _ X hX => he K X (hs K X hX)⟩

end InvariantTensorRank
