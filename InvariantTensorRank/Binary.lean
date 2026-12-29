module

public import InvariantTensorRank.Chunks

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Equiv
open scoped Classical

variable {K : Type*} [Field K] {ι Γ : Type} [Fintype ι] [DecidableEq ι]
variable [Fintype Γ] [DecidableEq Γ]

abbrev Bits (t : ℕ) := Fin t → Bool

def bitReindex (m : Γ → ℕ) (t : ℕ) :
    (Tickets m → Bits t) ≃ (∀ a, Fin (m a * t) → Bool) where
  toFun f a b := f ⟨a,(finProdFinEquiv.symm b : Fin (m a) × Fin t).1⟩
    (finProdFinEquiv.symm b).2
  invFun f j b := f j.1 (finProdFinEquiv (j.2,b))
  left_inv f := by ext; simp
  right_inv f := funext fun a => funext fun b => congrArg (f a) (finProdFinEquiv.apply_symm_apply b)

def bit (K : Type*) [Field K] (w : Γ → ι → Prop) (a : Γ) (x : ι → Bool) : K :=
  ∑ b : Bool, if (fun i => if w a i then b else false) = x then 1 else 0

def graph (K : Type*) [Field K] (w : Γ → ι → Prop) (m : Γ → ℕ) (t : ℕ) :=
  broadcast (fun _ : Fin t => false) (fun j : Tickets m => w j.1) K

omit [DecidableEq ι] in
theorem bit_product (w : Γ → ι → Prop) (m : Γ → ℕ) (t : ℕ)
    (x : ι → ∀ a, Fin (m a*t) → Bool) :
    bundle (bit K w) (fun a => m a * t) x =
      ∑ y : ∀ a, Fin (m a*t) → Bool,
        if (fun i a b => if w a i then y a b else false) = x then 1 else 0 := by
  let F := fun (a : Γ) (b : Fin (m a*t)) (y : Bool) =>
    if (fun i => if w a i then y else false) = (fun i => x i a b) then (1 : K) else 0
  change (∏ a, ∏ b, ∑ y, F a b y) = _
  simp_rw [Fintype.prod_sum (fun b y => F _ b y)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [F,Finset.prod_boole,Finset.mem_univ,true_implies]
  refine if_congr ⟨fun h => ?_,fun h => ?_⟩ rfl rfl
  · exact funext fun i => funext fun a => funext fun b => congrFun (h a b) i
  · exact fun a b => funext fun i => congrFun (congrFun (congrFun h i) a) b

omit [DecidableEq ι] in
theorem bit_graph (w : Γ → ι → Prop) (m : Γ → ℕ) (t : ℕ) :
    graph K w m t =
      pull (bundle (bit K w) (fun a => m a * t)) (J := fun _ => Tickets m → Bits t)
        (fun _ => bitReindex m t) := by
  funext x
  unfold pull
  rw [bit_product]
  unfold graph broadcast
  let _inst : DecidableEq (Tickets m) := fun a b => Classical.propDecidable (a = b)
  refine Fintype.sum_equiv (M := K) (bitReindex m t) _ _ fun y => ?_
  have hs (i : ι) : (fun a b => if w a i then bitReindex m t y a b else false) =
      bitReindex m t (view (fun _ : Fin t => false) (fun j : Tickets m => w j.1) i y) := by
    funext a b
    by_cases h : w a i <;> simp [bitReindex,view,h]
  have hh : ((fun i => view (fun _ : Fin t => false) (fun j : Tickets m => w j.1) i y) = x) ↔
      ((fun i a b => if w a i then bitReindex m t y a b else false) =
        fun i => bitReindex m t (x i)) := by
    rw [funext_iff,funext_iff (f := fun i a b =>
      if w a i then bitReindex m t y a b else false)]
    exact forall_congr' fun i => by rw [hs,(bitReindex m t).injective.eq_iff]
  split_ifs with h h' h'
  · rfl
  · exact (h' (hh.mp h)).elim
  · exact (h (hh.mpr h')).elim
  · rfl

omit [DecidableEq ι] in
theorem graph_bit (w : Γ → ι → Prop) (m : Γ → ℕ) (t : ℕ) :
    bundle (bit K w) (fun a => m a * t) =
      pull (graph K w m t) (J := fun _ => ∀ a, Fin (m a*t) → Bool)
        (fun _ => (bitReindex m t).symm) := by
  rw [bit_graph]
  funext x
  simp [pull]

universe u
theorem graph_control (ι Γ : Type) [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type u) [Field K] [CharZero K] (w : Γ → ι → Prop)
      (m : Γ → ℕ) (t : ℕ), (rank (graph K w m t) : ℝ) ≤
        C * (2 ^ ε) ^ ((∑ j, m j) * t) * asymptoticRank (graph K w m t) := by
  obtain ⟨C,hC,h⟩ := bundle_control.{u} (fun (_ : Γ) (_ : ι) => Bool) hε
  refine ⟨C,hC,fun K _ _ w m t => ?_⟩
  have hu : rank (graph K w m t) ≤ rank (bundle (bit K w) (fun a => m a * t)) := by
    rw [bit_graph]; exact rank_pull _ _
  have hl : asymptoticRank (bundle (bit K w) (fun a => m a * t)) ≤
      asymptoticRank (graph K w m t) := by
    rw [graph_bit]; exact asymptotic_pull _ _
  refine (Nat.cast_le.mpr hu).trans ((h K (bit K w) _).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end Requests
end InvariantTensorRank
