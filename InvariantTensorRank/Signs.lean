module

public import InvariantTensorRank.Tags

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Equiv
open scoped Classical

variable {K Q : Type*} [Field K] {ι J : Type} [Fintype ι] [Fintype J]
variable (d : Q) (w : J → ι → Prop) (l : J → ι)

def ordinary (j : J) (k : ι) : Prop := w j k ∧ k ≠ l j

def topBit (j : J) (k : ι) : Bool := decide (ordinary w l j k)

def permitted (i : ι) (j : J) (y : Q) (b : ι → Bool) : Prop :=
  (¬w j i → y = d ∧ b = topBit w l j) ∧ (ordinary w l j i → b i = true) ∧
  ∀ k, ¬ordinary w l j k → b k = false

def sign (K : Type*) [Field K] (j : J) (b : ι → Bool) : K :=
  ∏ k, if ordinary w l j k ∧ b k = false then -1 else 1

def atom (K : Type*) [Field K] (i : ι) (j : J) (y : Q) (b : ι → Bool) : K :=
  if permitted d w l i j y b then (if i = l j then sign w l K j b else 1) else 0

def mass (K : Type*) [Field K] (y : ι → J → Q) (b : ι → J → ι → Bool) : K :=
  ∏ i, ∏ j, atom d w l K i j (y i j) (b i j)

omit [Fintype J] in
theorem atom_top (K : Type*) [Field K] (i : ι) (j : J) (y : Q) (h : ¬w j i → y = d) :
    atom d w l K i j y (topBit w l j) = 1 := by
  have hp : permitted d w l i j y (topBit w l j) :=
    ⟨fun hn => ⟨h hn,rfl⟩,fun ho => by simp [topBit,ho],fun k hk => by simp [topBit,hk]⟩
  have hs : sign w l K j (topBit w l j) = 1 := by
    refine Finset.prod_eq_one fun k _ => ?_
    by_cases h' : ordinary w l j k <;> simp [topBit,h']
  simp [atom,hp,hs]

def flip (k : ι) (b : ι → Bool) (a : ι) := if a = k then !(b a) else b a

omit [Fintype ι] in
theorem flip_flip (k : ι) (b : ι → Bool) : flip k (flip k b) = b := by
  ext a
  by_cases h : a = k <;> simp [flip,h]

theorem prod_neg_one {A : Type} [Fintype A] (a : A) {u v : A → K}
    (ha : u a = -v a) (h : ∀ b, b ≠ a → u b = v b) :
    ∏ i, u i = -(∏ i, v i) := by
  have he : ∏ i ∈ Finset.univ.erase a, u i = ∏ i ∈ Finset.univ.erase a, v i :=
    Finset.prod_congr rfl fun i hi => h i (Finset.mem_erase.mp hi).1
  rw [← Finset.mul_prod_erase _ u (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ v (Finset.mem_univ a),ha,he,neg_mul]

omit [Fintype J] in
theorem sign_flip (K : Type*) [Field K] {j : J} {k : ι} (hk : ordinary w l j k)
    (b : ι → Bool) : sign w l K j (flip k b) = -sign w l K j b := by
  refine prod_neg_one k ?_ (fun a ha => by simp [flip,ha])
  cases h : b k <;> simp [flip,h,hk]

omit [Fintype ι] [Fintype J] in
theorem permit_flip {j : J} {i k : ι} (hi : w j i) (hik : i ≠ k)
    (hk : ordinary w l j k) (y : Q) (b : ι → Bool) :
    permitted d w l i j y (flip k b) ↔ permitted d w l i j y b := by
  have he (a : ι) (ha : ¬ordinary w l j a) : flip k b a = b a := by
    simp [flip,show a ≠ k from fun h => ha (h.symm ▸ hk)]
  simp only [permitted,hi,not_true_eq_false,false_implies,true_and,
    show flip k b i = b i by simp [flip,hik]]
  exact and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun ha => by rw [he a ha]

omit [Fintype J] in
theorem atom_flip (K : Type*) [Field K] {j : J} {i k : ι} (hi : w j i) (hik : i ≠ k)
    (hk : ordinary w l j k) (y : Q) (b : ι → Bool) :
    atom d w l K i j y (flip k b) =
      if i = l j then -atom d w l K i j y b else atom d w l K i j y b := by
  unfold atom
  rw [if_congr (permit_flip d w l hi hik hk y b) rfl rfl,sign_flip w l K hk]
  split_ifs <;> simp

def switch (j : J) (k : ι) (T : ι → Prop) (b : ι → J → ι → Bool) (i : ι) (a : J) :=
  if a = j ∧ T i then flip k (b i a) else b i a

omit [Fintype ι] [Fintype J] in
theorem switch_involution (j : J) (k : ι) (T : ι → Prop) :
    Function.Involutive (switch j k T) := by
  intro b
  funext i a
  simp only [switch]
  split <;> simp [flip_flip]

theorem mass_switch (K : Type*) [Field K] {j : J} {k : ι} {T : ι → Prop}
    (ht : T (l j)) (hs : ∀ i, T i → w j i ∧ i ≠ k) (hk : ordinary w l j k)
    (y : ι → J → Q) (b : ι → J → ι → Bool) :
    mass d w l K y (switch j k T b) = -mass d w l K y b := by
  refine prod_neg_one (l j) ?_ (fun i hi => Finset.prod_congr rfl fun a _ => ?_)
  · refine prod_neg_one j ?_ (fun a ha => by simp [switch,ha])
    simp only [switch,ht,and_self,ite_true]
    rw [atom_flip d w l K (hs _ ht).1 (hs _ ht).2 hk,ite_eq_left rfl]
  by_cases h : a = j ∧ T i
  · obtain ⟨rfl,hti⟩ := h
    simp only [switch,hti,and_self,ite_true]
    rw [atom_flip d w l K (hs _ hti).1 (hs _ hti).2 hk,ite_eq_right hi]
  simp only [switch,h,ite_false]

end Requests
end InvariantTensorRank
