module

public import InvariantTensorRank.Uniform

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def invariantSpace (K : Type*) [Field K] (I : ι → Type*) (n : ℕ) :
    Submodule K ((∀ i, Fin n → I i) → K) where
  carrier := {X | Invariant X}
  zero_mem' := by intro σ w; rfl
  add_mem' := by
    intro X Y hX hY σ w
    exact congrArg₂ (· + ·) (hX σ w) (hY σ w)
  smul_mem' := by
    intro c X hX σ w
    exact congrArg (c * ·) (hX σ w)

def tableEquiv (K : Type*) [Field K] (I : ι → Type*) (n : ℕ) :
    (Sym (∀ i, I i) n → K) ≃ₗ[K] invariantSpace K I n where
  toFun x := ⟨x ∘ positions I n, invariant_table x⟩
  invFun X := entries X.val
  left_inv x := funext fun s => congrArg x (Block.letter_read s)
  right_inv X := Subtype.ext (table_entries X.property)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem invariant_dimension (K : Type*) [Field K] (I : ι → Type*) [∀ i, Fintype (I i)] (n : ℕ) :
    Module.finrank K (invariantSpace K I n) = profileCount I n := by
  classical
  rw [← (tableEquiv K I n).finrank_eq, Module.finrank_pi, Word.profile_card]
  rfl

end Tensor

open Tensor
universe u
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def commonBound (I : ι → Type*) [∀ i, Fintype (I i)] (N : ℕ) (c : ℕ) : Prop :=
  1 ≤ c ∧ ∀ v : ℝ, 1 ≤ v →
    ∃ S : Finset ((∀ i, Fin N → I i) → ℚ),
      (S.card : ℝ) ≤ (profileCount I N : ℝ)^2 * c * v ∧
      (∀ Y ∈ S, rank Y = 1) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin N → I i) → K),
        Invariant X → asymptoticRank X ≤ v → X ∈ rationalSpan K S

theorem common_exists (I : ι → Type*) [∀ i, Fintype (I i)] (N : ℕ) :
    ∃ c : ℕ, commonBound.{u} I N c := by
  classical
  let D := Fintype.card (∀ i, Fin N → I i)
  refine ⟨D+1,Nat.succ_pos _,fun v hv => ?_⟩
  obtain ⟨r,p,A,hr,_,he⟩ := rational_rows.{u} (AlgebraicClosure ℚ) (positions I N)
    (show 1 ≤ v+1 by linarith)
  let Y := fun j => A j ∘ positions I N
  obtain ⟨S,hS,h1,hs⟩ := row_cover.{u} Y (R := D) (fun j => Nat.cast_le.mpr (rank_le_card _))
  refine ⟨S,hS.trans ?_,h1,fun K _ _ X hX ha => ?_⟩
  · have hr' : r ≤ profileCount I N := by rw [Word.profile_card] at hr; exact hr
    have hrr : r ≤ (profileCount I N)^2 := hr'.trans (Nat.le_self_pow (by decide) _)
    have hr'' : (r : ℝ) ≤ (profileCount I N : ℝ)^2 := by exact_mod_cast hrr
    refine le_trans (mul_le_mul hr'' (Nat.cast_le.mpr (Nat.le_succ D)) (by positivity)
      (by positivity)) ?_
    exact le_mul_of_one_le_right (by positivity) hv
  · have hentry : asymptoticRank (entries X ∘ positions I N) < v+1 := by
      rw [table_entries hX]; linarith
    have hsum : X = ∑ j, entries X (p j) • (algebraMap ℚ K ∘ Y j) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Y]
      exact (congrFun (table_entries hX).symm x).trans (he K _ hentry _)
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hs K j)

/-- A single function of the degree works at every threshold and every length. -/
theorem all_lengths (I : ι → Type*) [∀ i, Fintype (I i)] :
    ∃ c : ℕ → ℕ, (∀ N, commonBound.{u} I N (c N)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ N ≥ k, (c N : ℝ) ≤ 2 ^ (ε * N) := by
  classical
  let c (N : ℕ) := Nat.find (common_exists.{u} I N)
  refine ⟨c,fun N => Nat.find_spec _,fun ε hε => ?_⟩
  obtain ⟨k,hk⟩ := generators.{u} I (show 0 < ε / 2 by positivity)
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (2 : ℝ)
    (Real.one_lt_rpow (x := 2) (by norm_num) (show 0 < ε / 2 by positivity))
  refine ⟨max k l,fun N hN => ?_⟩
  obtain ⟨hkN,hlN⟩ := max_le_iff.mp hN
  let w := (2 : ℝ) ^ (ε / 2 * N)
  have hw : 2 ≤ w := by
    unfold w
    rw [Real.rpow_mul_natCast (by norm_num)]
    exact hl.le.trans (pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) (by positivity)) hlN)
  have hc : commonBound.{u} I N ⌈w⌉₊ := by
    refine ⟨Nat.ceil_pos.mpr (by linarith),fun v hv => ?_⟩
    obtain ⟨S,hS,h1,hs⟩ := hk N hkN v hv
    refine ⟨S,hS.trans ?_,h1,hs⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.le_ceil w)
      (by positivity)) (by positivity)
  calc
    _ ≤ (⌈w⌉₊ : ℝ) := Nat.cast_le.mpr (Nat.find_min' (common_exists.{u} I N) hc)
    _ ≤ w+1 := (Nat.ceil_lt_add_one (show 0 ≤ w by linarith)).le
    _ ≤ w*w := by nlinarith
    _ = _ := by unfold w; rw [← Real.rpow_add (by norm_num)]; congr 1; ring

end InvariantTensorRank
