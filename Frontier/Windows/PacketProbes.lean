/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketExtend

/-!
# Certification of many third-class test particles at a crossing
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands

variable {P : Flow Ω} {ω : Ω} {N R M T L J l : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y z u t : ℤ} {A B : Finset ℝ}

variable (P)

def Ready (ω : Ω) (N R M l : ℕ) (x y : ℤ) : Prop :=
  ∀ ⦃u⦄, P.speed ω u=P.speed ω x → (u-x).natAbs ≤ R →
    P.Probes ω N M l (P.contact ω x y) x u y

def Regular (ω : Ω) (N R M l : ℕ) (x y : ℤ) : Prop :=
  P.speed ω x ≠ P.speed ω y ∧ Quick (P.speed ω) (P.contact ω) R M x y ∧
    P.Ready ω N R M l x y

def rough (ω : Ω) (L N T R M l : ℕ) :=
  (P.events ω L N T).filter fun p => ¬P.Regular ω N R M l p.1 p.2

variable {P}

theorem shifted_near (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (hq : Quick (P.speed ω) (P.contact ω) R M x y)
    (hn : P.Near ω L t x y)
    (hu : P.speed ω u=P.speed ω x) (hz : P.speed ω z=P.speed ω y)
    (hux : (u-x).natAbs ≤ R) (hzy : (z-y).natAbs ≤ R) :
    P.Near ω (M+L) t u z := by
  refine hd.stays (hu.trans_ne ((hn.distinct he).trans_eq hz.symm)) ?_
  have := hq hu hz hux hzy
  have := hn.time hs
  omega

theorem ready_of_probe (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (h₁ : P.Near ω L (P.contact ω x y) x z)
    (h₂ : P.Near ω L (P.contact ω x y) y z)
    (hq : Quick (P.speed ω) (P.contact ω) R M x z)
    (hr : Quick (P.speed ω) (P.contact ω) R M y z)
    (hl : l ≤ (P.satellites ω N R z).card) :
    P.Ready ω N R (M+L) l x y := by
  intro u hu hux
  refine ⟨_,filter_subset ..,hl,fun _ h _ h' =>
    (mem_filter.mp h).2.1.trans (mem_filter.mp h').2.1.symm,?_⟩
  intro w hw
  obtain ⟨_,hw,hz⟩ := mem_filter.mp hw
  exact ⟨shifted_near hd hs he hq h₁ rfl hw (by simp) hz,
    shifted_near hd hs he hq h₁ hu hw hux hz,
    shifted_near hd hs he hr h₂ rfl hw (by simp) hz⟩

variable (P)

def flaws (ω : Ω) (A B : Finset ℝ) (L N T R M : ℕ) :=
  faultsIn (P.speed ω) (P.contact ω) (A ∪ B) N R (T+L) M

def blind (ω : Ω) (A B : Finset ℝ) (L N T R M l : ℕ) :=
  P.extend ω A N L ((Tail.axis N ×ˢ (P.ghost ω B N ∪ P.lonely ω B N R l)) ∪
    P.flaws ω A B L N T R M)

variable {P}

theorem check_probe (hs : P.Single ω) (he : P.Separated ω)
    (hx : x ∈ Tail.axis N) (hy : y ∈ Tail.axis N) (hz : z ∈ Tail.axis N)
    (ha : P.speed ω x ∈ A) (hb : P.speed ω y ∈ A) (ht : P.contact ω x y ∈ Tail.axis T)
    (hv : P.speed ω x ≠ P.speed ω y) (hn : P.Near ω L (P.contact ω x y) x z)
    (hu : (x,y) ∉ P.blind ω A B L N T R M l) :
    Quick (P.speed ω) (P.contact ω) R M x z ∧ l ≤ (P.satellites ω N R z).card := by
  have hd := hn.time hs
  have hr : (x,z) ∉ (Tail.axis N ×ˢ (P.ghost ω B N ∪ P.lonely ω B N R l)) ∪
      P.flaws ω A B L N T R M := by
    intro h
    exact hu (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hv,hb,z,h,by dsimp only;omega⟩)
  have hB : P.speed ω z ∈ B := by
    by_contra h
    exact hr (mem_union_left _ (mem_product.mpr
      ⟨hx,mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)⟩))
  constructor
  · by_contra h
    apply hr
    refine mem_union_right _ (faultsIn_mem hx hz (mem_union_left _ ha) (mem_union_right _ hB)
      (hn.distinct he) ?_ h)
    obtain ⟨_,_⟩ := mem_Icc.mp ht
    exact mem_Icc.mpr (by omega)
  by_contra! h
  exact hr (mem_union_left _ (mem_product.mpr
    ⟨hx,mem_union_right _ (mem_filter.mpr ⟨hz,hB,h⟩)⟩))

theorem regular_of_event (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (hh : (x,y) ∈ P.events ω L N T)
    (ha : P.speed ω x ∈ A) (hb : P.speed ω y ∈ A)
    (hf : (x,y) ∉ P.flaws ω A B L N T R M)
    (hu : (x,y) ∉ P.blind ω A B L N T R M l)
    (hw : (y,x) ∉ P.blind ω A B L N T R M l) :
    P.Regular ω N R (M+L) l x y := by
  obtain ⟨hh,t,ht,u,_,z,hz,⟨_,hxy,hxz,hyz,_⟩,_⟩ := mem_filter.mp hh
  obtain ⟨hx,hy⟩ := mem_product.mp hh
  dsimp only at hx hy hxy hxz hyz
  rw [←hs.contact_of hxy] at ht hxz hyz
  have hv := he _ _ _ hxy
  obtain ⟨h₁,hl⟩ := check_probe hs he hx hy hz ha hb ht hv hxz hu
  rw [hs.agree x] at ht hyz
  have h₂ := (check_probe hs he hy hx hz hb ha ht hv.symm hyz hw).1
  rw [hs.agree y] at ht hyz
  refine ⟨hv,?_,ready_of_probe hd hs he hxz hyz h₁ h₂ hl⟩
  have hq : Quick (P.speed ω) (P.contact ω) R M x y := by
    by_contra h
    apply hf
    have := mem_Icc.mp ht
    exact faultsIn_mem hx hy (mem_union_left _ ha) (mem_union_left _ hb) hv
      (mem_Icc.mpr (by omega)) h
  exact fun _ _ hu hz hux hzy => (hq hu hz hux hzy).trans (Nat.le_add_right ..)

theorem rough_bound (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (A B : Finset ℝ) (L N T R M l : ℕ) :
    (P.rough ω L N T R (M+L) l).card ≤
      2*((Tail.axis N).card*(P.ghost ω A N).card) + (P.flaws ω A B L N T R M).card +
      2*(P.blind ω A B L N T R M l).card := by
  let Z := Tail.axis N ×ˢ P.ghost ω A N
  let U := P.blind ω A B L N T R M l
  have h : P.rough ω L N T R (M+L) l ⊆
      ((Z ∪ Z.image Prod.swap) ∪ P.flaws ω A B L N T R M) ∪ (U ∪ U.image Prod.swap) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hh,hn⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hh).1
    by_contra h₀
    rw [mem_union,mem_union,mem_union,mem_union] at h₀
    apply hn
    refine regular_of_event hd hs he hh ?_ ?_ (fun h => h₀ (.inl (.inr h)))
      (fun h => h₀ (.inr (.inl h))) (fun h => h₀ (.inr (.inr (mem_image_of_mem _ h))))
    · exact by_contra fun h => h₀ (.inl (.inl (.inr (mem_image.mpr
        ⟨(y,x),mem_product.mpr ⟨hy,mem_filter.mpr ⟨hx,h⟩⟩,rfl⟩))))
    exact by_contra fun h => h₀ (.inl (.inl (.inl (mem_product.mpr
      ⟨hx,mem_filter.mpr ⟨hy,h⟩⟩))))
  have hb (S : Finset (ℤ × ℤ)) : (S ∪ S.image Prod.swap).card ≤ 2*S.card := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le)
  apply ((card_le_card h).trans (card_union_le ..)).trans
  rw [←card_product]
  exact Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (hb Z) le_rfl)) (hb U)

end Flow

end Directions.BandGap.Lift.Rank.Wild
