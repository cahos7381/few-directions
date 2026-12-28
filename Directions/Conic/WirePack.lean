module

public import Directions.Conic.WirePool

/-!
# A packing in which each point-time pair occurs at most once
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}


abbrev Slot (P : Finset ℂ) (r : ℕ) := Path P r × ℕ
variable {v₀ v₁ : Slot P r}

def sites (U : Finset (Path P r)) := U ×ˢ range r
def center (v : Slot P r) := v.1.p
def stamp (v : Slot P r) := v.1.time v.2
def support (v : Slot P r) := v.1.X
def link (v : Slot P r) := v.1.ends v.2

structure Pack (U : Finset (Path P r)) (T : ℕ) : Prop where
  pos : 16≤r
  small : ∀ a∈U, a.X.card≤T
  single : ∀ a∈U, ∀ b∈U, ∀ i<r, ∀ j<r, a.p=b.p → a.time i=b.time j → a=b
  large : P.card^2≤272*(U.card*r)

theorem slot_iff : v₀∈sites U ↔ v₀.1∈U ∧ v₀.2<r := by simp [sites]

theorem sites_card (U : Finset (Path P r)) : (sites U).card=U.card*r := by
  rw [sites,card_product,card_range]

theorem packing (hP : Regular P) (hm : (slopeSet P).card≤P.card+k)
    (hr : 16≤r) (hl : 10^6*r*(k+10)≤P.card) (ht : 36*P.card≤T^2) (hx : modest P) :
    ∃ U : Finset (Path P r), Pack U T := by
  obtain ⟨Z,hZ,hl',hmode⟩ := residue (pool P r T) (by omega : 0<34*r)
  have ha (v : ↥Z) := from_pool hP hr (hZ v.property)
  choose f hf hs hlo hhi using ha
  have hd {v w : ↥Z} {i j : ℕ} (hij : i<r) (hji : j<r)
      (he : (f v).p=(f w).p) (ht : (f v).time i=(f w).time j) : v=w := by
    apply Subtype.ext
    apply Prod.ext _ ((hf v).symm.trans (he.trans (hf w)))
    have hh := hmode _ v.property _ w.property
    have h₁ := hlo v
    have h₂ := hlo w
    have h₃ := hhi v
    have h₄ := hhi w
    unfold Path.time at ht
    exact le_antisymm (hh.le_of_lt_add (by omega)) (hh.symm.le_of_lt_add (by omega))
  have hinj : Function.Injective f := by
    intro v w he
    exact hd (i:=0) (j:=0) (by omega) (by omega) (by rw [he]) (by rw [he])
  refine ⟨Z.attach.image f,hr,?_,?_,?_⟩
  · intro a ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    exact hs v
  · intro a ha b hb i hi j hj hp he
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    obtain ⟨w,_,rfl⟩ := mem_image.mp hb
    exact congrArg f (hd hi hj hp he)
  rw [card_image_of_injective _ hinj,card_attach]
  have hh := pool_large hP hm hr hl ht hx
  linarith only [hh,hl']

theorem contact (hP : Regular P) (hv : v₀∈sites U) :
    Edge P (stamp v₀) (center v₀) (link v₀).1 :=
  v₀.1.central hP (slot_iff.mp hv).2

theorem first_mem (hP : Regular P) (hv : v₀∈sites U) : (link v₀).1∈support v₀ :=
  (v₀.1.distinct hP).mem (v₀.2+7) (by have := (slot_iff.mp hv).2;omega)

namespace Pack

variable (H : Pack U T)
include H

theorem single_slot (hv : v₀∈sites U) (hw : v₁∈sites U)
    (hp : center v₀=center v₁) (ht : stamp v₀=stamp v₁) : v₀=v₁ := by
  obtain ⟨ha,hi⟩ := slot_iff.mp hv
  obtain ⟨hb,hj⟩ := slot_iff.mp hw
  have he := H.single _ ha _ hb _ hi _ hj hp ht
  unfold stamp Path.time at ht
  rw [he] at ht
  exact Prod.ext he (by omega)

theorem same_key (hP : Regular P) (hv : v₀∈sites U) (hw : v₁∈sites U)
    (hp : center v₀=center v₁) (he : (link v₀).1=(link v₁).1) : v₀=v₁ := by
  have hh := contact hP hv
  rw [hp,he] at hh
  exact H.single_slot hv hw hp (hh.index (contact hP hw))

theorem same_time (hP : Regular P) (hv : v₀∈sites U) (hw : v₁∈sites U)
    (ht : stamp v₀=stamp v₁) (he : (link v₀).1=(link v₁).1) : v₀=v₁ := by
  have hh := (contact hP hv).flip
  rw [ht,he] at hh
  exact H.single_slot hv hw (hP.unique hh (contact hP hw).flip) ht

theorem size (hP : Regular P) : U.card*r≤P.card^2 := by
  rw [←sites_card,sq,←card_product]
  apply card_le_card_of_injOn (fun v => (center v,(link v).1))
  · exact fun v hv => mem_product.mpr ⟨v.1.valid,(contact hP hv).snd⟩
  intro v hv w hw he
  exact H.same_key hP hv hw (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem copies (hP : Regular P) (ha : a₀∈U) :
    (U.filter fun b => a₀.X=b.X).card≤T^2 := by
  apply le_trans _ (Nat.pow_le_pow_left (H.small _ ha) 2)
  rw [sq,←card_product]
  have hv (a) (h : a∈U) : (a,0)∈sites U := slot_iff.mpr ⟨h,by have := H.pos;omega⟩
  apply card_le_card_of_injOn (fun a => (a.p,(a.ends 0).1))
  · intro a he
    obtain ⟨ha,h⟩ := mem_filter.mp he
    rw [h]
    exact mem_product.mpr ⟨a.root,first_mem hP (hv _ ha)⟩
  intro v hv' w hw' he
  exact congrArg Prod.fst (H.same_key hP (hv _ (mem_filter.mp hv').1)
    (hv _ (mem_filter.mp hw').1) (congrArg Prod.fst he) (congrArg Prod.snd he))

end Pack

end Wiring

end Directions
