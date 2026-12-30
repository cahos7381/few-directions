module

public import Lift30.Background.Orders.SharedExpense

/-!
# The centre forces opposite phases
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem Near.meet (a : Near P Q A B n D C₀) {S T : Finset ℂ}
    (hs : n ≤ S.card+2*D) (ht : n ≤ 2*T.card+2*D)
    (hu : (S ∪ T).card ≤ n+128*D^2) : ∃ x ∈ S, x ∈ T := by
  have := a.arithmetic
  have := a.two
  have := card_union_add_card_inter S T
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S ∩ T).card by omega)
  exact ⟨x,mem_inter.mp hx⟩

theorem Layers.pow (l : Layers A B h u v) (hx : x ∈ A) : x^h = u^h :=
  (mem_layer l.pos (unit_ne l.unit)).mp (l.left hx)

theorem neg_eq {x y : ℂ} (he : x^h = y^h) : (-x)^h = (-y)^h := by
  rw [← neg_one_mul,← neg_one_mul y,mul_pow,mul_pow,he]

theorem opposite_flip {x y : ℂ} (he : x^h = (-y)^h) : y^h = (-x)^h := by
  simpa only [neg_neg] using (neg_eq he).symm

theorem phase_even {x : ℂ} (hn : x ≠ 0) (he : x^h = (-x)^h) : Even h := by
  rcases Nat.even_or_odd h with he'|ho
  · exact he'
  rw [ho.neg_pow] at he
  exact (pow_ne_zero h hn (neg_eq_self.mp he.symm)).elim

theorem Near.central (a : Near P Q A B n D C₀) (l : Layers A B h u v) (hz : 0 ∈ Q) :
    u^h = (-v)^h := by
  have hs : A.image (· ^ 2) ⊆ crossCodes P Q := by
    apply image_subset_iff.mpr
    intro x hx
    refine mem_cross.mpr ⟨x,a.left hx,0,hz,unit_ne (l.arc.unit hx),?_⟩
    rw [sub_zero,code_unit (l.arc.unit hx)]
  have ht := a.spare l
    (show SplitArc (crossCodes A B ∪ A.image (· ^ 2)) (2*h) from
      ⟨_,_,l.old.double,l.arc.squares.double,Subset.refl _⟩)
    (union_subset (part a.left a.swap.left) hs)
  have ha : A.card ≤ 2*(A.image (· ^ 2)).card := pairs_card A
  have := a.sizes
  obtain ⟨x,hx,hx'⟩ := a.meet (by rw [l.length];exact (a.order l).1) (by omega) ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
  rw [l.angles,mem_layer l.pos
    (neg_ne_zero.mpr (mul_ne_zero (unit_ne l.unit) (unit_ne l.unit')))] at hx
  rw [pow_two,mul_pow,l.pow hy,←mul_neg,mul_pow] at hx
  exact mul_left_cancel₀ (pow_ne_zero h (unit_ne l.unit)) hx

theorem Near.at_zero (a : Near P Q A B n D C₀) (l : Layers A B h u v) (hz : 0 ∈ P ∪ Q) :
    u^h = (-v)^h := by
  rcases mem_union.mp hz with hz|hz
  · exact opposite_flip (a.swap.central l.swap hz)
  exact a.central l hz

theorem Near.coincide (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (hp : p ∈ P) (h₀ : p ≠ 0) (ho : ‖p‖ ≠ 1)
    {S : Finset ℂ} (hs : n ≤ S.card+2*D) (he : S ⊆ domain P Q A B p) :
    ∃ x ∈ B, x ∈ S := by
  have h : B ⊆ domain P Q A B p :=
    fun _ hx => domain_mem.mpr (.inl (.inl ⟨hp,hx⟩))
  have := a.sizes
  exact a.meet (by omega) (by omega) ((card_le_card (union_subset h he)).trans
    (a.cap l (mem_union_left _ hp) h₀ ho))



theorem Near.shared (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (hp : p ∈ P) (hq : p ∈ Q) (h₀ : p ≠ 0) : u^h = v^h := by
  by_cases ho : ‖p‖ = 1
  · have he : p ∈ A ∪ B := by
      by_contra he
      exact a.main.offCurve p (mem_sdiff.mpr ⟨mem_union_left _ hp,he⟩) ho
    have h₁ := a.trace.symm ▸ (show p ∈ P ∩ (A ∪ B) from mem_inter.mpr ⟨hp,he⟩)
    have h₂ := a.trace'.symm ▸ (show p ∈ Q ∩ (A ∪ B) from mem_inter.mpr ⟨hq,he⟩)
    exact (l.pow h₁).symm.trans (l.swap.pow h₂)
  have := a.sizes
  obtain ⟨x,hx,hy⟩ := a.coincide l hp h₀ ho (S := A) (by omega)
    (fun _ ht => domain_mem.mpr (.inl (.inr ⟨hq,ht⟩)))
  exact (l.pow hy).symm.trans (l.swap.pow hx)

theorem Near.opposed (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (hp : p ∈ P) (hq : -p ∈ Q) (h₀ : p ≠ 0) (ho : ‖p‖ ≠ 1) : u^h = (-v)^h := by
  have := a.sizes
  obtain ⟨x,hx,hy⟩ := a.coincide l hp h₀ ho (S := negs A) (by rw [negs_size];omega)
    (fun _ ht => domain_mem.mpr (.inr (.inr ⟨hq,mem_negs.mp ht⟩)))
  exact (l.pow (mem_negs.mp hy)).symm.trans (neg_eq (l.swap.pow hx))

theorem Near.same_side (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (hp : p ∈ P) (hq : -p ∈ P) (h₀ : p ≠ 0) (ho : ‖p‖ ≠ 1) : Even h := by
  have := a.sizes
  obtain ⟨x,hx,hy⟩ := a.coincide l hp h₀ ho (S := negs B) (by rw [negs_size];omega)
    (fun _ ht => domain_mem.mpr (.inr (.inl ⟨hq,mem_negs.mp ht⟩)))
  exact phase_even (unit_ne (l.swap.arc.unit hx))
    ((l.swap.pow hx).trans (l.swap.pow (mem_negs.mp hy)).symm)

theorem Near.paired (a : Near P Q A B n D C₀) (hz : 0 ∉ P ∪ Q) :
    SymmetricAtZero ((P ∪ Q) \ (A ∪ B)) := by
  let E := (P ∪ Q) \ (A ∪ B)
  have hn : 0 ∉ E := fun h => hz (mem_sdiff.mp h).1
  have hc : (E.image symmetry).card < D := by
    have ht := a.main.count
    rwa [erase_eq_of_notMem hn] at ht
  have he : E.card+(A ∪ B).card = (P ∪ Q).card := card_sdiff_add_card_eq_card a.main.sub
  have := a.near
  intro p hp
  by_contra ht
  have hq : symmetry (-p) = symmetry p := neg_sq _
  have h₁ := pairs_card (insert (-p) E)
  rw [card_insert_of_notMem ht,image_insert,hq,insert_eq_of_mem
    (mem_image_of_mem symmetry (show p ∈ E from hp))] at h₁
  dsimp only [E] at *
  omega

theorem Near.odd_phase (a : Near P Q A B n D C₀) (l : Layers A B h u v) (hh : Odd h) :
    u^h = (-v)^h := by
  by_cases hz : 0 ∈ P ∪ Q
  · exact a.at_zero l hz
  obtain ⟨I,i⟩ := a.poles
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < I.card by have := i.count;have := a.two;omega)
  obtain ⟨h,h₀,ho⟩ := a.info i hp
  have hn := (mem_sdiff.mp (a.paired hz p (mem_erase.mp (i.sub hp)).2)).1
  rcases mem_union.mp h with h|h <;> rcases mem_union.mp hn with hn|hn
  · exact ((Nat.not_even_iff_odd.mpr hh) (a.same_side l h hn h₀ ho)).elim
  · exact a.opposed l h hn h₀ ho
  · exact opposite_flip (a.swap.opposed l.swap h hn h₀ ho)
  exact ((Nat.not_even_iff_odd.mpr hh) (a.swap.same_side l.swap h hn h₀ ho)).elim

end Duo

end Directions
