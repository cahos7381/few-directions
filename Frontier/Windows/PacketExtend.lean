/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketFaults
public import Frontier.Windows.PacketPatch

/-!
# Controlling the number of extra crossings attached to an observation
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

variable {P : Flow Ω} {ω : Ω} {N R M T L J : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y z t : ℤ} {A : Finset ℝ}

theorem Near.time (h : P.Near ω L t x y) (hs : P.Single ω) :
    (P.contact ω x y-t).natAbs ≤ L := by
  obtain ⟨j,hj,hh⟩ := h
  rw [hs.contact_of hh]
  obtain ⟨_,_⟩ := mem_Icc.mp hj
  omega

theorem Near.distinct (h : P.Near ω L t x y) (he : P.Separated ω) :
    P.speed ω x ≠ P.speed ω y := by
  obtain ⟨j,hj,hh⟩ := h
  exact he _ _ _ hh

theorem Travelling.stays (hd : P.Travelling ω) (hv : P.speed ω x ≠ P.speed ω y)
    (ht : (P.contact ω x y-t).natAbs ≤ L) : P.Near ω L t x y :=
  ⟨P.contact ω x y-t,mem_Icc.mpr (by omega),by rw [add_sub_cancel];exact hd.contacts hv⟩

variable (P)

def ghost (ω : Ω) (A : Finset ℝ) (N : ℕ) :=
  (Tail.axis N).filter fun i => P.speed ω i ∉ A

def satellites (ω : Ω) (N R : ℕ) (z : ℤ) :=
  (Tail.axis N).filter fun i => P.speed ω i=P.speed ω z ∧ (i-z).natAbs ≤ R

def lonely (ω : Ω) (A : Finset ℝ) (N R l : ℕ) :=
  (Tail.axis N).filter fun z => P.speed ω z ∈ A ∧ (P.satellites ω N R z).card < l

def extend (ω : Ω) (A : Finset ℝ) (N L : ℕ) (E : Finset (ℤ × ℤ)) :=
  (Tail.axis N ×ˢ Tail.axis N).filter fun p =>
    P.speed ω p.1 ≠ P.speed ω p.2 ∧ P.speed ω p.2 ∈ A ∧
    ∃ z, (p.1,z) ∈ E ∧ (P.contact ω p.1 p.2-P.contact ω p.1 z).natAbs ≤ L

variable {P}

theorem lonely_count (hm : 0 < R) (N l : ℕ) :
    (P.lonely ω A N R l).card ≤ l*(A.card*(Tail.axis (N/R+1)).card) := by
  rw [←card_product]
  let f (z : ℤ) := (P.speed ω z,z/(R:ℤ))
  refine Bands.charge (E:=P.lonely ω A N R l) (m:=l) f (fun z h =>
    mem_product.mpr ⟨(mem_filter.mp h).2.1,Bands.bucket hm (mem_filter.mp h).1⟩) ?_
  intro p hp
  let S := (P.lonely ω A N R l).filter (fun i => f i=p)
  rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact (card_eq_zero.mpr h).le.trans (Nat.zero_le _)
  have hl := (mem_filter.mp (mem_filter.mp hi).1).2.2
  apply le_trans _ hl.le
  apply card_le_card
  intro j hj
  have he : f j=f i := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,congrArg Prod.fst he,
    bucket_close hm (congrArg Prod.snd he)⟩

theorem RayPlot.extend_bound (hp : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hd : P.Travelling ω) (A : Finset ℝ) (L : ℕ) (E : Finset (ℤ × ℤ)) :
    (P.extend ω A N L E).card ≤ E.card*(A.card*(2*L+1)) := by
  let I := P.extend ω A N L E
  have hh (p) (h : p ∈ I) : ∃ z, (p.1,z) ∈ E ∧
      (P.contact ω p.1 p.2-P.contact ω p.1 z).natAbs ≤ L := (mem_filter.mp h).2.2.2
  choose! g hg using hh
  let send (p : ℤ × ℤ) :=
    ((p.1,g p),P.speed ω p.2,P.contact ω p.1 p.2-P.contact ω p.1 (g p))
  rw [←Tail.size_axis L,←card_product,←card_product]
  apply card_le_card_of_injOn send
  · intro p h
    have hl := (hg p h).2
    exact mem_product.mpr ⟨(hg p h).1,mem_product.mpr
      ⟨(mem_filter.mp h).2.2.1,mem_Icc.mpr (by dsimp only [send];omega)⟩⟩
  rintro ⟨x,y⟩ h ⟨u,z⟩ h' hh'
  simp only [send,Prod.mk.injEq] at hh'
  obtain ⟨⟨rfl,hg⟩,hv,ht⟩ := hh'
  rw [hg] at ht
  obtain ⟨hxy,hn,_⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact Prod.ext rfl (hp.injective_contact he hd hx hy
    (mem_product.mp (mem_filter.mp h').1).2 hn hv (sub_left_inj.mp ht))

theorem FiniteSpeeds.ghost_small (hp : P.FiniteSpeeds ω) {C : ℕ} (hc : 0<C) (q : ℕ) :
    ∃ A : Finset ℝ, ∀ᶠ T : ℕ in atTop, q*(P.ghost ω A (C*T)).card < T := by
  obtain ⟨A,h⟩ := hp (C*q)
  have ht : Tendsto (fun T : ℕ => C*T) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hc) tendsto_id
  refine ⟨A,?_⟩
  filter_upwards [ht.eventually h] with T hT
  rw [mul_assoc] at hT
  exact Nat.lt_of_mul_lt_mul_left hT

theorem lonely_small (P : Flow Ω) (ω : Ω) (A : Finset ℝ) (C l q : ℕ) (hc : 0<C) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ T : ℕ in atTop, q*(P.lonely ω A (C*T) R l).card < T := by
  filter_upwards [eventually_gt_atTop (q*l*A.card*7*C)] with R hR
  filter_upwards [eventually_ge_atTop R] with T hT
  have hr := (Nat.zero_le _).trans_lt hR
  have hn := hT.trans (Nat.le_mul_of_pos_left T hc)
  apply Nat.lt_of_mul_lt_mul_left (a:=R)
  calc
    _ ≤ R*(q*(l*(A.card*(Tail.axis (C*T/R+1)).card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (lonely_count hr _ _))
    _ = q*l*A.card*(R*(Tail.axis (C*T/R+1)).card) := by ring
    _ ≤ q*l*A.card*(7*(C*T)) := Nat.mul_le_mul_left _ (axis_bins hn)
    _ = q*l*A.card*7*C*T := by ring
    _ < R*T := Nat.mul_lt_mul_of_pos_right hR (hr.trans_le hT)

end Flow

end Directions.BandGap.Lift.Rank.Wild
