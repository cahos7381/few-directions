module

public import Directions.Conic.PencilMatch
public import Directions.Conic.LoomPartners

/-!
# Using both ends of a small block to record all observers
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring Wiring.Sectors
variable {P : Finset ℂ} {a b c p q x y : ℂ} {K i j H d A N Q : ℕ}
  {E : Finset (ℂ × ℂ)} {t r : ℂ × ℂ}

def bare (P : Finset ℂ) (L : ℕ) := lonely P L 1 (fun _ _ => ())

def usable (P : Finset ℂ) (L : ℕ) := Sectors.pairs P \ bare P L

def outside (P : Finset ℂ) (t : ℂ × ℂ) := (P.erase t.1).erase t.2

def label (t : ℂ × ℂ) (p : ℂ) := (slope t.1 t.2,slope t.1 p,slope t.2 p)

def row (P : Finset ℂ) (t : ℂ × ℂ) := (outside P t).image (label t)

theorem pair_mem (h : t ∈ Sectors.pairs P) : t.1∈P ∧ t.2∈P ∧ t.1≠t.2 := by
  obtain ⟨ht,h⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp ht).1,(mem_product.mp ht).2,fun e => h.ne (congrArg Complex.re e)⟩

theorem outside_mem (h : p∈outside P t) : p∈P ∧ t.1≠p ∧ t.2≠p := by
  obtain ⟨hn,h⟩ := mem_erase.mp h
  obtain ⟨hm,h⟩ := mem_erase.mp h
  exact ⟨h,hm.symm,hn.symm⟩

theorem outside_sub (t : ℂ × ℂ) : outside P t ⊆ P := fun _ h => (outside_mem h).1

theorem row_card (hp : Regular P) (h : t∈Sectors.pairs P) : (row P t).card=P.card-2 := by
  obtain ⟨ha,hb,hab⟩ := pair_mem h
  have hi : Set.InjOn (label t) ↑(outside P t) := by
    intro p h₁ q h₂ he
    exact Jet.slope_injective hp ha (mem_erase.mp h₁).2 (mem_erase.mp h₂).2
      (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) he)
  rw [row,card_image_of_injOn hi,outside,
    card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hb⟩),card_erase_of_mem ha]
  omega

theorem mate_third {s : ℂ → Unit} (hm : Mates P i j 1 s a b) (p : ℂ) :
    ∃ c ∈ P, a≠c ∧ b≠c ∧ c≠p ∧
      (i≤tick P a b ∧ tick P a b<j) ∧ (i≤tick P a c ∧ tick P a c<j) ∧
      (i≤tick P b c ∧ tick P b c<j) := by
  obtain ⟨U,V,ha,hb,h⟩ := hm
  have hm : ∃ c ∈ U, a≠c ∧ c≠p := by
    obtain ⟨x,hx⟩ := card_pos.mp (ha.many true)
    obtain ⟨y,hy⟩ := card_pos.mp (ha.many false)
    obtain ⟨hx,hxa⟩ := mem_filter.mp hx
    obtain ⟨hy,hya⟩ := mem_filter.mp hy
    simp only [ite_true] at hxa
    simp only [Bool.false_eq_true,ite_false] at hya
    by_cases he : x=p
    · exact ⟨y,hy,fun h => hya.ne (congrArg Complex.re h),fun h =>
        (hxa.trans hya).ne (congrArg Complex.re (he.trans h.symm))⟩
    exact ⟨x,hx,fun h => hxa.ne' (congrArg Complex.re h),he⟩
  obtain ⟨c,hc,hac,hcp⟩ := hm
  have hh := h c hc b hb.mem
  refine ⟨c,ha.sub hc,hac,fun h => hh.1.ne' (congrArg Complex.re h),hcp,
    (h a ha.mem b hb.mem).2,ha.clique a ha.mem c hc hac,?_⟩
  rw [tick_symm]
  exact hh.2

theorem row_sub (hp : Regular P) (ht : t∈usable P L) :
    row P t ⊆ keys (slopeSet P) (group (slopeSet P) L) := by
  obtain ⟨h,hn⟩ := mem_sdiff.mp ht
  obtain ⟨ha,hb,hab⟩ := pair_mem h
  let j := groupOf P L t
  have hm : Mates P (j*L) ((j+1)*L) 1 (fun _ => ()) t.1 t.2 := by
    by_contra hne
    exact hn (mem_filter.mpr ⟨h,hne⟩)
  intro z hz
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hz
  obtain ⟨ho,hap,hbp⟩ := outside_mem hp'
  obtain ⟨c,hc,hac,hbc,hcp,hu,hv,hw⟩ := mate_third hm p
  have md {x y : ℂ} (hx : x∈P) (hy : y∈P) (he : x≠y) :=
    Jet.seen_sub hx (Jet.ray_mem hy he)
  exact visible hp ha hb hc ho hab hac hbc hap hbp hcp
    (md ha hb hab) (md ha hc hac) (md hb hc hbc)
    (md ha ho hap) (md hb ho hbp) (md hc ho hcp)
    ((Nat.div_eq_of_lt_le hu.1 hu.2).trans (Nat.div_eq_of_lt_le hw.1 hw.2).symm)
    ((Nat.div_eq_of_lt_le hv.1 hv.2).trans (Nat.div_eq_of_lt_le hw.1 hw.2).symm)

end Directions.ViewPencils
