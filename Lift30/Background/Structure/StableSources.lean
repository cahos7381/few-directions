module

public import Lift30.Background.Structure.StableUnion

/-!
# Accounting for poles whose negatives are present
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Trim

variable {P A I : Finset ℂ} {p : ℂ} {D h : ℕ}

def twins (P I : Finset ℂ) := I.filter fun p => -p ∈ P

def targets (P A : Finset ℂ) (p : ℂ) := if -p ∈ P then both A else A

def imbalance (A : Finset ℂ) := (both A).card - A.card

theorem targets_sum (P A I : Finset ℂ) :
    (∑ p ∈ I, (targets P A p).card) = I.card*A.card + (twins P I).card*imbalance A := by
  have hs : A ⊆ both A := subset_union_left
  have hv (p : ℂ) : (targets P A p).card =
      A.card + (if -p ∈ P then imbalance A else 0) := by
    have := card_le_card hs
    unfold targets imbalance
    split <;> omega
  simp only [hv,sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,twins]

/-- Choose one representative from each noncentral orbit. -/
structure Poles (P A I : Finset ℂ) (D : ℕ) : Prop where
  sub : I ⊆ (P \ A).erase 0
  inj : Set.InjOn symmetry ↑I
  count : I.card = D-1
  cover : ∀ x ∈ (P \ A).erase 0, x ∈ I ∨ -x ∈ I

theorem Layered.poles (b : Layered P A D h) : ∃ I, Poles P A I D := by
  have hc := b.main.almost_full b.near
  obtain ⟨I,hi,hj,hc'⟩ := representatives _ hc.ge
  have he : I.image symmetry = ((P \ A).erase 0).image symmetry :=
    eq_of_subset_of_card_le (image_mono _ hi) (by rw [card_image_of_injOn hj,hc,hc'])
  refine ⟨I,hi,hj,hc',?_⟩
  intro x hx
  have hu := mem_image_of_mem symmetry hx
  rw [←he] at hu
  obtain ⟨y,hy,he⟩ := mem_image.mp hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl|he
  · exact Or.inl hy
  exact Or.inr (he ▸ hy)

theorem Poles.partition (b : Layered P A D h) (i : Poles P A I D) :
    (P \ A).erase 0 = I ∪ negs (twins P I) ∧ Disjoint I (negs (twins P I)) := by
  constructor
  · apply Subset.antisymm
    · intro x hx
      rcases i.cover x hx with hx'|hx'
      · exact mem_union_left _ hx'
      exact mem_union_right _ (mem_negs.mpr (mem_filter.mpr ⟨hx',by
        rw [neg_neg];exact (mem_sdiff.mp (mem_erase.mp hx).2).1⟩))
    refine union_subset i.sub ?_
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp (mem_negs.mp hx)
    rw [neg_neg] at ht
    obtain ⟨h₀,hx'⟩ := mem_erase.mp (i.sub hx)
    refine mem_erase.mpr ⟨neg_ne_zero.mp h₀,mem_sdiff.mpr ⟨ht,?_⟩⟩
    intro ha
    exact b.main.offCurve _ hx' (by rw [norm_neg];exact b.main.onCurve _ ha)
  apply disjoint_left.mpr
  intro x hx hx'
  have hy := (mem_filter.mp (mem_negs.mp hx')).1
  have he := i.inj hy hx (neg_sq x)
  exact (mem_erase.mp (i.sub hx)).1 (neg_eq_self.mp he)

theorem Poles.sizes (b : Layered P A D h) (i : Poles P A I D) :
    (P \ A).card = I.card+(twins P I).card+(if 0 ∈ P then 1 else 0) := by
  obtain ⟨he,hd⟩ := i.partition b
  have hc := congrArg Finset.card he
  rw [card_union_of_disjoint hd,negs_size] at hc
  have ha : 0 ∉ A := fun h => unit_ne (b.main.onCurve 0 h) rfl
  by_cases h₀ : 0 ∈ P
  · rw [ite_eq_left h₀,←hc,card_erase_add_one (mem_sdiff.mpr ⟨h₀,ha⟩)]
  have ht : 0 ∉ P \ A := fun h => h₀ (mem_sdiff.mp h).1
  rw [ite_eq_right h₀,←hc,erase_eq_of_notMem ht,add_zero]

theorem Poles.data (b : Layered P A D h) (i : Poles P A I D) (hp : p ∈ I) :
    p ∈ P ∧ p ≠ 0 ∧ ‖p‖ ≠ 1 := by
  obtain ⟨h₀,hp⟩ := mem_erase.mp (i.sub hp)
  exact ⟨(mem_sdiff.mp hp).1,h₀,b.main.offCurve _ hp⟩

theorem Poles.seen (b : Layered P A D h) (i : Poles P A I D) (hp : p ∈ I) :
    (targets P A p).image (fan p) ⊆ codes P := by
  obtain ⟨hp',_,ho⟩ := i.data b hp
  apply image_subset_iff.mpr
  intro x hx
  unfold targets at hx
  split at hx
  · rename_i hn
    have he := mem_both.mp hx
    have hu : ‖x‖ = 1 :=
      he.elim (b.main.onCurve x) (fun h => by rw [←norm_neg];exact b.main.onCurve _ h)
    exact Hidden.cover_fan hp' hn ho hu (he.imp (b.main.sub ·) (b.main.sub ·))
  exact code_sub_mem (b.main.sub hx) hp' (fun h => ho (h ▸ b.main.onCurve x hx))

theorem twice_root (hh : 0 < h) {x : ℂ} (hx : x ∈ roots h) : x ∈ roots (2*h) := by
  rw [mem_roots (by omega),mul_comm 2,pow_mul,(mem_roots hh).mp hx,one_pow]

theorem both_double (hh : 0 < h) (ha : A ⊆ roots h) : both A ⊆ roots (2*h) :=
  Trim.double (by omega) (even_two_mul _) (fun _ hx => twice_root hh (ha hx))

theorem targets_double (P : Finset ℂ) (p : ℂ) (hh : 0 < h) (ha : A ⊆ roots h) :
    targets P A p ⊆ roots (2*h) := by
  unfold targets
  split
  · exact both_double hh ha
  exact fun _ hx => twice_root hh (ha hx)

theorem Poles.lower {U : Finset ℂ} (b : Layered P A D h) (i : Poles P A I D)
    (hu : U ⊆ roots (2*h)) (hs : U ⊆ codes P) :
    U.card + (D-1)*A.card + (twins P I).card * imbalance A + 10*(D-1) ≤
      (codes P).card + 28*(D-1)^2 := by
  have hl : U ⊆ layer (2*h) (-1) := by
    intro x hx
    rw [mem_layer (by have := b.pos;omega) (by norm_num), (even_two_mul h).neg_one_pow]
    exact (mem_roots (by have := b.pos;omega)).mp (hu hx)
  have hv := outside_budget U I (targets P A) (by have := b.pos;omega) hl
    (fun p _ => targets_double P p b.pos b.layer.sub) (fun _ hp => (i.data b hp).2) i.inj
  have hc : U ∪ I.biUnion (fun p => outside (2*h) (targets P A p) p) ⊆ codes P := by
    refine union_subset hs ?_
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact i.seen b hp (mem_sdiff.mp hx).1
  rw [targets_sum,i.count] at hv
  linarith only [hv,card_le_card hc]

end LinearBound

end Directions
