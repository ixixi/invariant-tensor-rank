module

public import InvariantTensorRank.Relative

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Balanced
open Tensor Word
open scoped Classical
universe v

def weight (n : ℕ) : Sym Bool (3*n) :=
  ⟨Multiset.replicate n true + Multiset.replicate (2*n) false, by simp; omega⟩

variable {n : ℕ}

theorem weight_iff (x : Fin (3*n) → Bool) :
    profile x = weight n ↔ (Finset.univ.filter fun j => x j = true).card = n := by
  have h (a : Bool) : Multiset.count a (profile x : Multiset Bool) =
      (Finset.univ.filter fun j => x j = a).card := by
    change Multiset.count a (Finset.univ.val.map x) = _
    rw [Multiset.count_map]
    simp_rw [eq_comm (a := a)]
    rfl
  have hw (a : Bool) : Multiset.count a (weight n : Multiset Bool) =
      (if a then n else 2*n) := by cases a <;> simp [weight, Multiset.mem_replicate]
  constructor
  · intro he
    rw [← h,he,hw]
    rfl
  · intro he
    apply Sym.ext
    apply Multiset.ext.mpr
    intro a
    rw [h,hw]
    cases a
    · have h' := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => x j = true)
      simp only [he,Bool.not_eq_true,Finset.card_univ,Fintype.card_fin] at h'
      change (Finset.univ.filter fun j => x j = false).card = 2*n
      omega
    · exact he

abbrev Part (n : ℕ) := {s : Finset (Fin (3*n)) // s.card = n}

def positions (n : ℕ) : Content (weight n) ≃ Part n where
  toFun x := ⟨Finset.univ.filter fun j => x.val j = true, (weight_iff _).mp x.property⟩
  invFun s := ⟨fun j => decide (j ∈ s.val), (weight_iff _).mpr (by simpa using s.property)⟩
  left_inv x := Subtype.ext (by funext; simp)
  right_inv s := Subtype.ext (by ext; simp)

def tripartition (K : Type*) [Field K] (n : ℕ) (x : Fin 3 → Part n) : K :=
  if ∀ j, ∃! i, j ∈ (x i).val then 1 else 0

def onWords (K : Type*) [Field K] (n : ℕ) :=
  pull (tripartition K n) (J := fun _ => Content (weight n)) (fun _ => positions n)

theorem invariant (K : Type*) [Field K] (n : ℕ) :
    contentInvariant (fun _ : Fin 3 => weight n) (onWords K n) := by
  intro σ x
  have h : (∀ j, ∃! i, (x i).val (σ j) = true) ↔ (∀ j, ∃! i, (x i).val j = true) :=
    ⟨fun H j => by simpa using H (σ.symm j),fun H j => H (σ j)⟩
  simp only [onWords,pull,tripartition,positions,Equiv.coe_fn_mk,act,Finset.mem_filter,
    Finset.mem_univ,true_and,Function.comp_apply,h]

/-- Transfer the relative comparison to triples of subsets, uniformly in K. -/
theorem comparison {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (K : Type v) [Field K] [CharZero K] (n : ℕ), n₀ ≤ n →
      (rank (tripartition K n) : ℝ) ≤ asymptoticRank (tripartition K n) ^ (1+ε) := by
  obtain ⟨n₀,h⟩ := relative.{v} (fun _ : Fin 3 => Bool) hε
  refine ⟨n₀,fun K _ _ n hn => ?_⟩
  have h' := h K (3*n) (by omega) _ _ (invariant K n)
  have he : pull (onWords K n) (J := fun _ => Part n) (fun _ => (positions n).symm) =
      tripartition K n := by funext x; simp [pull,onWords]
  have hl : rank (tripartition K n) ≤ rank (onWords K n) :=
    (congrArg rank he.symm).le.trans (rank_pull _ _)
  exact (Nat.cast_le.mpr hl).trans (h'.trans (Real.rpow_le_rpow (asymptotic_nonneg _)
    (asymptotic_pull _ _) (by positivity)))

end Balanced
end InvariantTensorRank
