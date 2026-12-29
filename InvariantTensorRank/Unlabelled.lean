module

public import InvariantTensorRank.Envelope

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Q]
variable {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)
variable (K : Type*) [Field K] (m : (∀ i, I i) → ℕ)

/-- Each admissible multiset of positions is necessarily a set for active types. -/
def unlabelledCount (x : ∀ i, Content (p i)) : ℕ :=
  Fintype.card {a : ∀ v, Sym (Fin n) (m v) //
    legal p z Sigma.fst (canonical m a) x}

def unlabelled (x : ∀ i, Content (p i)) : K :=
  unlabelledCount p z m x

theorem unlabelled_count (hg : shared z (M := Tickets m) Sigma.fst)
    (x : ∀ i, Content (p i)) :
    Fintype.card {f : Tickets m → Fin n // legal p z Sigma.fst f x} =
    (∏ v, (m v).factorial) * unlabelledCount p z m x := by
  let A := ∀ v, Perm (Fin (m v))
  let S := {a : ∀ v, Sym (Fin n) (m v) // legal p z Sigma.fst (canonical m a) x}
  let T := {f : Tickets m → Fin n // legal p z Sigma.fst f x}
  let F : A × S → T := fun b => ⟨canonical m b.2.val ∘ sigmaCongrRight b.1,
    (legal_reindex p z (sigmaCongrRight b.1) Sigma.fst _ x).mpr b.2.property⟩
  have hre (b : A × S) : summary m (F b).val = b.2.val := by
    funext v
    exact (profile_perm (rep (b.2.val v)) (b.1 v)).trans (profile_rep _)
  have hi : Function.Injective F := by
    rintro ⟨σ,a⟩ ⟨τ,b⟩ he
    have hab : a = b := Subtype.ext ((hre (σ,a)).symm.trans
      ((congrArg (fun c : T => summary m c.val) he).trans (hre (τ,b))))
    subst b
    refine Prod.ext ?_ rfl
    change σ = τ
    funext v
    apply Equiv.ext
    intro j
    obtain ⟨i,hi,_⟩ := hg ⟨v,j⟩ (Classical.arbitrary ι)
    have hh := a.property.1 ⟨v,σ v j⟩ ⟨v,τ v j⟩ i
      (congrFun (congrArg Subtype.val he) ⟨v,j⟩) hi hi
    simpa using hh
  have hs : Function.Surjective F := by
    rintro ⟨f,hf⟩
    choose τ hτ using fun v => perm_of_profile (x := rep (summary m f v))
      (y := fun j => f ⟨v,j⟩) (profile_rep _)
    have he : canonical m (summary m f) = f ∘ sigmaCongrRight τ :=
      funext fun j => (congrFun (hτ j.1) j.2).symm
    have hl : legal p z Sigma.fst (canonical m (summary m f)) x := by
      rw [he]
      exact (legal_reindex p z (sigmaCongrRight τ) Sigma.fst f x).mpr hf
    refine ⟨(fun v => (τ v).symm,⟨summary m f,hl⟩),Subtype.ext ?_⟩
    funext j
    obtain ⟨v,j⟩ := j
    change rep (summary m f v) ((τ v).symm j) = f ⟨v,j⟩
    simpa using (congrFun (hτ v) ((τ v).symm j)).symm
  have h := (Fintype.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)).symm
  simpa only [Fintype.card_prod,A,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin] using! h

theorem diagram_eq_factor (hg : shared z (M := Tickets m) Sigma.fst) :
    diagram p z K m =
      ((∏ v, (m v).factorial : ℕ) : K) • unlabelled p z K m := by
  funext x
  rw [diagram,incidence_sum,Pi.smul_apply,smul_eq_mul,unlabelled,← Nat.cast_mul,
    ← unlabelled_count p z m hg x,count_true]
  rw [Nat.cast_sum]
  refine Finset.sum_congr (by ext; simp) fun f _ => ?_
  by_cases h : legal p z (M := Tickets m) Sigma.fst f x <;> simp [h]

variable {p z m}
variable {e : Tickets m × Place ι Q ↪ Fin n}
variable (L : Layout p z (J := Tickets m) Sigma.fst e)
variable (l : Tickets m → ι) (d : Q)

def signedCount (a : (∀ i, I i) → ℕ) (y : ι → Tickets m → Q) : ℤ :=
  ∑ b : ι → Tickets m → ι → Bool,
    (unlabelledCount p z a (fun i => L.word i (pack y b i)) : ℤ) *
    ∏ i, ∏ j, if permitted d (active z (M := Tickets m) Sigma.fst) l i j (y i j) (b i j)
      then (if i = l j then
        ∏ k, if ordinary (active z (M := Tickets m) Sigma.fst) l j k ∧ b i j k = false
             then (-1:ℤ) else 1
        else 1) else 0

omit [Nonempty ι] [Fintype Q] in
theorem signed_cast (a : (∀ i, I i) → ℕ) (y : ι → Tickets m → Q) :
    (signedCount L l d a y : K) = extract L l d K (unlabelled p z K a) y := by
  rw [extract_apply]
  simp only [signedCount,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_prod,
    apply_ite Int.cast,Int.cast_neg,Int.cast_one,Int.cast_zero,unlabelled,mass,atom,sign]
  refine Finset.sum_congr (by ext; simp) fun b _ => ?_
  refine congrArg (fun a : K => (unlabelledCount p z _ _ : K) * a) ?_
  refine Finset.prod_congr (by ext; simp) fun i _ => Finset.prod_congr (by ext; simp) fun j _ => ?_
  split_ifs <;> rfl

theorem unlabelled_extract (hg : shared z (M := Tickets m) Sigma.fst)
    (hl : ∀ j : Tickets m, active z Sigma.fst j (l j)) :
    extract L l d K (unlabelled p z K m) = sharing d z K m := by
  have hq := extract_factor L l d ℚ hg hl
  rw [diagram_eq_factor p z ℚ m hg,map_smul] at hq
  have hf : ((∏ v, (m v).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
  have hh := smul_right_injective _ hf hq
  funext y
  have hint : signedCount L l d m y =
      ∑ b : Tickets m → Q,
        if (fun i => view d (active z (M := Tickets m) Sigma.fst) i b) = y then 1 else 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [signed_cast ℚ L l d,hh]
    simp only [broadcast,Int.cast_sum,apply_ite Int.cast,Int.cast_one,Int.cast_zero]
    exact Finset.sum_congr (by ext; simp) fun _ _ => if_congr Iff.rfl rfl rfl
  rw [← signed_cast,hint]
  simp only [sharing,broadcast,Int.cast_sum,apply_ite Int.cast,Int.cast_one,Int.cast_zero]
  exact Finset.sum_congr (by ext; simp) fun _ _ => if_congr Iff.rfl rfl rfl

theorem unlabelled_zero (hg : shared z (M := Tickets m) Sigma.fst)
    (hl : ∀ j : Tickets m, active z Sigma.fst j (l j))
    (a : (∀ i, I i) → ℕ) (ha : shared z (M := Tickets a) Sigma.fst)
    (hn : ¬m ≤ a) :
    extract L l d K (unlabelled p z K a) = 0 := by
  have hq : extract L l d ℚ (diagram p z ℚ a) = 0 :=
    extract_zero L l d ℚ hg hl _ ha fun _ h => hn (complete_le h)
  rw [diagram_eq_factor p z ℚ a ha,map_smul] at hq
  have hf : ((∏ v, (a v).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
  have hh := (smul_eq_zero.mp hq).resolve_left hf
  funext y
  have hint : signedCount L l d a y = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [signed_cast ℚ L l d,hh,Int.cast_zero]
    rfl
  rw [← signed_cast,hint,Int.cast_zero]
  rfl


theorem unlabelled_invariant (hg : shared z (M := Tickets m) Sigma.fst) :
    contentInvariant p (unlabelled p z K m) := by
  have hq : contentInvariant p (diagram p z ℚ m) := incidence_invariant p z _
  rw [diagram_eq_factor p z ℚ m hg] at hq
  have hf : ((∏ v, (m v).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
  intro σ x
  have hh := hq σ x
  rw [Pi.smul_apply,Pi.smul_apply,smul_right_inj hf] at hh
  exact congrArg (fun n : ℕ => (n : K)) (Nat.cast_injective (R := ℚ) hh)

variable {K} {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K} {u : ℕ}

theorem unlabelled_maximal [∀ i, Nonempty (I i)] (hz : regular p z) (hs : supportBound p z s c u)
    (hx : X = ∑ a ∈ s, c a • unlabelled p z K a)
    (hn : ∀ i, u * (Fintype.card Q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n)
    (hm : Maximal (fun a => a ∈ s) m) :
    ∃ L : ∀ i, (Tickets m → Q) → Content (p i) → K,
      localMap X L = c m • sharing d z K m := by
  obtain ⟨x,f,hf⟩ := (hs m hm.1).1.2.2
  have hcard (i : ι) : Fintype.card (Tickets m × Place ι Q) ≤ n / Fintype.card (I i) := by
    rw [Nat.le_div_iff_mul_le Fintype.card_pos,Fintype.card_prod,ticket_count]
    simp only [Place,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hs m hm.1).1.1)).trans (hn i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    ((hcard (Classical.arbitrary ι)).trans ((Nat.div_le_self _ _).trans_eq (Fintype.card_fin n).symm))
  obtain ⟨L⟩ := allocate p z _ e hf (fun i => (hcard i).trans (hz i _)) (d,fun _ : ι => false)
  have hg := (hs m hm.1).1.2.1
  choose l hl using fun j => hg j (Classical.arbitrary ι)
  refine ⟨probe L l d K,?_⟩
  change extract L l d K X = _
  rw [hx,map_sum,Finset.sum_eq_single_of_mem m hm.1]
  · rw [map_smul,unlabelled_extract K L l d hg (fun j => (hl j).1)]
  intro a ha hne
  have h0 : extract L l d K (unlabelled p z K a) = 0 := by
    apply unlabelled_zero K L l d hg (fun j => (hl j).1) _ (hs _ ha).1.2.1
    exact fun hle => hne (le_antisymm (hm.2 ha hle) hle)
  rw [map_smul,h0,smul_zero]

theorem unlabelled_lower [∀ i, Nonempty (I i)] (hz : regular p z) (hs : supportBound p z s c u)
    (hx : X = ∑ a ∈ s, c a • unlabelled p z K a)
    (hn : ∀ i, u * (Fintype.card Q * 2^Fintype.card ι) * Fintype.card (I i) ≤ n)
    (hm : m ∈ s) :
    rank (sharing d z K m) ≤ rank X ∧ asymptoticRank (sharing d z K m) ≤ asymptoticRank X := by
  obtain ⟨b,hb,hmax⟩ := s.exists_le_maximal hm
  obtain ⟨L,hL⟩ := unlabelled_maximal d hz hs hx hn hmax
  let e : Tickets m ↪ Tickets b := ⟨fun j => ⟨j.1,Fin.castLE (hb j.1) j.2⟩,by
    rintro ⟨a,i⟩ ⟨c,j⟩ he
    have he' : a = c := congrArg Sigma.fst he
    subst c
    have hh : i.val = j.val := congrArg (fun k : Tickets b => k.2.val) he
    rw [Fin.ext hh]⟩
  have hg := (hs b hmax.1).1.2.1
  have hl := broadcast_mono K d (active z (M := Tickets b) Sigma.fst)
    (fun j => by obtain ⟨i,hi,_⟩ := hg j (Classical.arbitrary ι); exact ⟨i,hi⟩) e
  let a := c b
  have ha : a ≠ 0 := (hs b hmax.1).2
  have he : sharing d z K b = a⁻¹ • localMap X L := by rw [hL,inv_smul_smul₀ ha]
  refine ⟨hl.1.trans ?_,hl.2.trans ?_⟩
  · change rank (sharing d z K b) ≤ _
    rw [he]
    exact (rank_smul _ _).trans (localMap_rank _ _)
  · change asymptoticRank (sharing d z K b) ≤ _
    rw [he]
    exact (asymptotic_smul _ _).trans (localMap_asymptotic _ _)

theorem unlabelled_independent [∀ i, Nonempty (I i)] (K : Type*) [Field K] (hz : regular p z)
    {u : ℕ} (hn : ∀ i, u * 2^Fintype.card ι * Fintype.card (I i) ≤ n) :
    LinearIndepOn K (unlabelled p z K) {m | eligible p z u m} := by
  rw [linearIndepOn_iff']
  intro s c hs hx m hm
  by_contra hne
  let t := s.filter fun a => c a ≠ 0
  have ht : supportBound p z t c u := fun a ha =>
    ⟨hs (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  have h0 : (0 : (∀ i, Content (p i)) → K) = ∑ a ∈ t, c a • unlabelled p z K a := by
    unfold t
    rw [Finset.sum_filter]
    refine hx.symm.trans (Finset.sum_congr rfl fun a _ => ?_)
    by_cases h : c a = 0 <;> simp [h]
  have h := (unlabelled_lower (fun _ : Fin 0 => false) hz ht h0 (by simpa [Fintype.card_fun] using hn) (Finset.mem_filter.mpr ⟨hm,hne⟩)).2
  have hb := h.trans (asymptotic_le_rank _)
  rw [(rank_zero_iff _).mpr rfl,Nat.cast_zero] at hb
  have hl := (network_volume K (ht m (Finset.mem_filter.mpr ⟨hm,hne⟩)).1.2.1 0).trans
    (pow_le_pow_left₀ (asymptotic_nonneg _) hb _)
  rw [zero_pow Fintype.card_pos.ne'] at hl
  norm_num at hl


end Requests
end InvariantTensorRank
