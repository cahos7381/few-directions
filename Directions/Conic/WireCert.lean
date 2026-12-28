module

public import Directions.Conic.WireProtected

/-!
# Compatibility of certificates obtained from the two observers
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

variable {R : ℕ} {u₀ : ℕ × ℂ}

theorem Tied.unique (hP : Regular P) (h : Good P s p)
    (hx : Tied P s p X) (hy : Tied P s p Y) : X=Y := by
  have hd : Distinct (X∩Y) (fun i => across P s p (i+1)) 4 :=
    ⟨fun i hi => mem_inter.mpr ⟨hx.holds i (by omega),hy.holds i (by omega)⟩,
      fun i hi j hj he => Nat.add_right_cancel (h.different (by omega) (by omega) he)⟩
  exact hx.full.same hP.gen hy.full hd.size

def Certified (P : Finset ℂ) (R : ℕ) (p q : ℂ) :=
  ∃ X, Good P (tick P p q) p ∧ Tied P (tick P p q) p X ∧ Tied P (tick P p q) q X ∧
    q∈lamps P X ∧ R≤(lamps P X).card

def certified (P : Finset ℂ) (R : ℕ) :=
  (P ×ˢ P).filter fun e => Certified P R e.1 e.2

def litFamily (P : Finset ℂ) (R : ℕ) :=
  P.powerset.filter fun X => Full P X ∧ R≤(lamps P X).card

theorem family_lit : X∈litFamily P R ↔ Full P X ∧ R≤(lamps P X).card :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1.sub,h⟩⟩

theorem Certified.pair (hP : Regular P) (ha : Certified P R p q) (hb : Certified P R q p) :
    (p,q) ∈ (litFamily P R).biUnion fun X => lamps P X ×ˢ lamps P X := by
  obtain ⟨X,hx,hp,_,hq,hr⟩ := ha
  obtain ⟨Y,_,_,hy,h',_⟩ := hb
  rw [tick_symm] at hy
  have he := hp.unique hP hx hy
  exact mem_biUnion.mpr ⟨X,family_lit.mpr ⟨hp.full,hr⟩,mem_product.mpr ⟨he.symm ▸ h',hq⟩⟩

theorem certified_hits (hP : Regular P) (h : Secure P s (r+193) p) (hr : R+2890≤r) :
    r ≤ ((range r).filter fun i => Certified P R p (route P s p (i+96))).card+2890 := by
  obtain ⟨X,hx⟩ := hP.local_conic (h.1 0 (by omega))
  obtain ⟨α,β,γ,hh⟩ := hP.run h hx
  have hu : R≤(lamps P X).card := by have := hh.many hP;omega
  have he := card_filter_add_card_filter_not (s:=range r) fun i => route P s p (i+96)∈lamps P X
  rw [card_range] at he
  apply he.ge.trans
  apply Nat.add_le_add _ (hh.dark hP)
  apply card_le_card
  intro i hi
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  have hn := mem_range.mp hi
  have ho := hP.both h hx (by omega : i+96≤r+193)
  have hy := hP.interval (h.2 (i+96) (by omega)) (by omega : 1<r+193+18) ho
  have hv := (hP.routing h.1 hx (by omega : i+96<r+193+2)).2
  apply mem_filter.mpr
  refine ⟨hi,X,?_⟩
  rw [hv.at_tick]
  exact ⟨h.1 (i+96+1) (by omega),hP.interval (i:=i+96+1) (s:=s) h.1 (by omega : i+96+1<r+193+2) hx,
    hy,hq,hu⟩

set_option maxRecDepth 3000 in
theorem certified_mass (hP : Regular P) (hr : R+2890≤r) :
    r*(intactAll P (r+193)).card ≤ r*(certified P R).card+2890*(intactAll P (r+193)).card := by
  let A := intactAll P (r+193)
  let good (v : ℕ × ℂ) (i : ℕ) := Certified P R v.2 (route P v.1 v.2 (i+96))
  have ha (v) (hv : v∈A) : Secure P v.1 (r+193) v.2 := by
    unfold A intactAll at hv
    exact (mem_filter.mp hv).2
  have hb (v) (hv : v∈A) : r≤((range r).filter (good v)).card+2890 :=
    certified_hits hP (ha _ hv) hr
  have hc (i) (hi : i∈range r) : (A.filter fun v => good v i).card≤(certified P R).card := by
    have hh (v) (hv : v∈A) : Edge P (v.1+(i+96)+1) v.2 (route P v.1 v.2 (i+96)) :=
      ((ha v hv).1 (i+96) (by have := mem_range.mp hi;omega)).vertical (by decide : 1<6)
    apply card_le_card_of_injOn (fun v => (v.2,route P v.1 v.2 (i+96)))
    · intro v hv
      obtain ⟨hv,hg⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(hh _ hv).fst,(hh _ hv).snd⟩,hg⟩
    intro v hv w hw he
    have hv' := hh v (mem_filter.mp hv).1
    obtain ⟨a,b⟩ := Prod.mk.inj
      (show (v.2,route P v.1 v.2 (i+96))=(w.2,route P w.1 w.2 (i+96)) from he)
    rw [b,a] at hv'
    exact Prod.ext (Nat.add_right_cancel (Nat.add_right_cancel
      (hv'.index (hh _ (mem_filter.mp hw).1)))) a
  have hh := sum_le_sum hb
  have hd := sum_le_sum hc
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at hh
  simp only [card_filter] at hh hd
  rw [sum_comm] at hh
  rw [sum_const,card_range,smul_eq_mul] at hd
  change r*A.card≤r*(certified P R).card+2890*A.card
  linarith only [hh,hd]

end Wiring

end Directions
