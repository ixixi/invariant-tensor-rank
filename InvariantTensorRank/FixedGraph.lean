module

public import InvariantTensorRank.Power
public import InvariantTensorRank.GraphBound

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Equiv
open scoped Classical

variable {K : Type*} [Field K] {ι Γ : Type} [Fintype ι] [DecidableEq ι]
variable [Fintype Γ] [DecidableEq Γ]

def unitGraph (K : Type*) [Field K] (w : Γ → ι → Prop) (m : Γ → ℕ) :=
  broadcast false (fun j : Tickets m => w j.1) K

omit [DecidableEq ι] in
theorem broadcast_power {M : Type} [Fintype M] (w : M → ι → Prop) (t : ℕ) (h : ∀ j, ∃ i, w j i) :
    broadcast (fun _ : Fin t => false) w K = pull (power (broadcast false w K) t)
      (J := fun _ => M → Bits t) (fun _ x b j => x j b) := by
  funext x
  simp only [pull,power,broadcast_value _ _ h]
  split_ifs with hx
  · obtain ⟨y,rfl⟩ := hx
    symm
    refine Finset.prod_eq_one (fun b _ => ite_eq_left ⟨fun j => y j b,?_⟩)
    funext i j
    simp only [view,ite_apply]
  · symm
    by_contra hn
    have a (b : Fin t) : ∃ y, (fun i => view false w i y) = fun i j => x i j b := by
      by_contra h
      exact hn (Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right h))
    choose y hy using a
    refine hx ⟨fun j b => y b j,?_⟩
    funext i j b
    simpa only [view,ite_apply] using congrFun (congrFun (hy b) i) j

theorem graph_exponent (w : Γ → ι → Prop) (m : Γ → ℕ) (t : ℕ)
    (h₀ : ∀ j : Tickets m, ∃ i, w j.1 i) :
    asymptoticRank (graph K w m t) = asymptoticRank (unitGraph K w m) ^ t := by
  rw [← asymptotic_power]
  apply le_antisymm
  · unfold graph unitGraph
    rw [broadcast_power _ _ h₀]
    exact asymptotic_pull _ _
  have h : power (unitGraph K w m) t = pull (graph K w m t)
      (J := fun _ => Fin t → Tickets m → Bool) (fun _ x j b => x b j) := by
    unfold graph unitGraph
    rw [broadcast_power _ _ h₀]
    rfl
  rw [h]
  exact asymptotic_pull _ _

universe u
theorem fixed_graph_control (K : Type*) [Field K]
    (ι Γ : Type) [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Type u) [Field E] [Algebra K E] (w : Γ → ι → Prop)
      (m : Γ → ℕ) (t : ℕ), (rank (graph E w m t) : ℝ) ≤
        C * (2 ^ ε) ^ ((∑ j, m j) * t) * asymptoticRank (graph E w m t) := by
  choose B hB hb using fun w : Γ → ι → Prop => fixed_bundle (bit K w) hε
  obtain ⟨b,hb'⟩ := (Set.finite_range B).bddAbove
  let C := max b 1
  have hc : 1 ≤ C := le_max_right _ _
  refine ⟨C,hc,fun E _ _ w m t => ?_⟩
  have h : graph E w m t = algebraMap K E ∘ graph K w m t := by
    funext x
    simp only [graph,broadcast,Function.comp_apply,map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [h,arbitrary_extension]
  have hu : rank (graph K w m t) ≤ rank (bundle (bit K w) (fun a => m a * t)) := by
    rw [bit_graph]; exact rank_pull _ _
  have hl : asymptoticRank (bundle (bit K w) (fun a => m a * t)) ≤
      asymptoticRank (graph K w m t) := by
    rw [graph_bit]; exact asymptotic_pull _ _
  refine (Nat.cast_le.mpr ((rank_extend _ _).trans hu)).trans ((hb w _).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right ((hb' (Set.mem_range_self w)).trans
    (le_max_left _ _)) (by positivity)) hl (asymptotic_nonneg _) (by positivity)

end Requests
end InvariantTensorRank
