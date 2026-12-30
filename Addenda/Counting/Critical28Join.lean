module

public import Addenda.Counting.Critical28Anchor

/-!
# Join the two possible exceptional labels before counting a critical slice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

def sections (T : Finset ℂ) (h : ℕ) (b : ℂ) := (pack T h b).image (fun A => slice h A b)

theorem sections_sub (ht : UnitSet T) (ho : Odd T.card) :
    sections T h b ⊆ catalogue (slice h T (b*b)) := by
  intro X hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  have s := ((in_pack ht ho).mp ha).2.1.inner
  exact (in_catalogue (slice_unit ht _ _) s.odd).mpr s

theorem sections_disjoint (ht : UnitSet T) (ho : Odd T.card) :
    Disjoint (sections T h b) (sections T h (-b)) := by
  refine disjoint_left.mpr ?_
  intro X hx hy
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨B,hB,he⟩ := mem_image.mp hy
  obtain ⟨f,s,-⟩ := (in_pack ht ho).mp ha
  obtain ⟨x,hx⟩ := in_fibre s.alone.1
  have hz := (in_slice.mp (he.symm.subset hx)).2
  rw [(in_slice.mp hx).2] at hz
  exact unit_ne (s.label f.unit) (by linear_combination hz/2)

theorem joined (ht : UnitSet T) (ho : Odd T.card) :
    (pack T h b).card ≤ ((pack T h b).image (proj h)).card*(sections T h b).card := by
  let g (p : Finset ℂ × Finset ℂ) := Phase.lift h (p.1.erase b) ∪ p.2
  have hs : pack T h b ⊆ (((pack T h b).image (proj h)) ×ˢ (sections T h b)).image g := by
    intro A hA
    have hg := ((in_pack ht ho).mp hA).2.1
    exact mem_image.mpr ⟨(proj h A,slice h A b),mem_product.mpr
      ⟨mem_image_of_mem _ hA,mem_image_of_mem _ hA⟩,hg.recover.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_product ..).le)

theorem combine (ht : UnitSet T) (hr : RigidChoice T) (hh : 2≤h)
    (s : Split A T h b) (f : Solution A T)
    (hf : ∀ B c, Solution B T → Good B T h c → ((pack T h c).image (proj h)).card≤q) :
    (row T h).card ≤ q*(catalogue (slice h T (b*b))).card := by
  have he (c : ℂ) : (pack T h c).card ≤ q*(sections T h c).card := by
    rcases (pack T h c).eq_empty_or_nonempty with h|⟨B,hB⟩
    · rw [h,card_empty];exact Nat.zero_le _
    obtain ⟨g,t⟩ := (in_pack ht f.odd).mp hB
    exact (joined ht f.odd).trans (Nat.mul_le_mul_right _ (hf _ _ g t))
  refine (card_le_card (row_sub ht hr hh s f)).trans ((card_union_le ..).trans
    ((Nat.add_le_add (he b) (he (-b))).trans ?_))
  rw [←mul_add,←card_union_of_disjoint (sections_disjoint ht f.odd)]
  exact Nat.mul_le_mul_left _ (card_le_card (union_subset (sections_sub ht f.odd)
    (by simpa only [neg_mul_neg] using sections_sub (b:= -b) (h:=h) ht f.odd)))

def insideRate (r : ℕ) : ℕ := if r=1 then 2 else 2^(r+1)
def outsideRate (k h : ℕ) : ℕ := if k=3 ∧ h=2 then 1 else 2^(k/h)

theorem inside (s : Split A T h b) (ht : UnitSet T) :
    (catalogue (slice h T (b*b))).card ≤ insideRate (slice h A b).card := by
  have hu := slice_unit ht h (b*b)
  unfold insideRate
  split
  next e =>
    have hc : (slice h T (b*b)).card=1 := by have := s.inner.width;omega
    exact (catalogue_bound hu).trans (by rw [hc];decide)
  exact (count_bound hu s.rigid s.inner.width).le

theorem Split.indices (s : Split A T h b) (hk : A.card=k) :
    k/h=(proj h A).card-1 ∧ k%h=(slice h A b).card := by
  have h₁ := s.small
  have h₂ := card_pos.mpr (in_fibre s.alone.1)
  have hs : (slice h A b).card<h := by omega
  rw [←hk,s.size,mul_comm _ h,Nat.mul_add_div s.low.pos,Nat.div_eq_of_lt hs,add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hs]
  exact ⟨rfl,rfl⟩

def bill (k h : ℕ) : ℕ :=
  if 2≤h ∧ 0<k%h ∧ 2*(k%h)≤h then outsideRate k h*insideRate (k%h) else 0

theorem precise (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hk : 2≤k) (hn : ¬Punctured T k) (hh : 2≤h) : (row T h).card≤bill k h := by
  rcases (row T h).eq_empty_or_nonempty with hz|⟨A,hA⟩
  · rw [hz,card_empty];exact Nat.zero_le _
  obtain ⟨f,b,s,-⟩ := (in_row ht (by exact ⟨k-1,by omega⟩)).mp hA
  obtain ⟨hj,hp⟩ := s.indices (by have := f.width;omega : A.card=k)
  have he : 0<k%h ∧ 2*(k%h)≤h := by rw [hp];exact ⟨card_pos.mpr (in_fibre s.alone.1),s.small⟩
  rw [bill,ite_eq_left (And.intro hh he),hp]
  refine (combine ht hr hh s f (q:=outsideRate k h) ?_).trans (Nat.mul_le_mul_left _ (inside s ht))
  intro B c g t
  unfold outsideRate
  split
  next e => exact two_proj ht hr hn hw hk t.1 g e.2 e.1
  rw [hj,s.depth t.1]
  exact choices (power_unit ht _) t.1.outer.width (t.1.label g.unit) (projected ht f.odd)

end Critical

end Bands
end Directions
