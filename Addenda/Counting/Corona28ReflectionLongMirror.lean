module

public import Addenda.Counting.Corona28ReflectionLongAxis

/-!
# Counting mirror-invariant samples after centering the phase arc
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


open Symmetry Turn.Brace

/-- The total number of fixed samples over all h axes. -/
def longMirror (k h n : ℕ) :=
  if Odd k then
    if Odd h then h*oneFix (k*h) n else (h/2)*(twoFix (k*h) n+noFix (k*h) n)
  else h*noFix (k*h) n

def longCount (k h n : ℕ) :=
  (h*Bands.turns (k*h) h n+longMirror k h n)/(2*h)

namespace Axis

variable (s : Axis X)
include s

theorem mirror (hh : 0<h) (hc : c∈roots h) :
    Mirror (Phase.lift h X) (reflection c) := by
  have hu := roots_unit hh hc
  have hn := unit_ne hu
  have he := s.maps hh (group_mem.mpr (.inr ⟨c,hc,rfl⟩))
  refine ⟨fun _ hx => he.subset (mem_image_of_mem _ hx),?_⟩
  intro z _
  rw [reflection_apply hn,reflection_apply hn,map_mul,conj_conj,←mul_assoc,unit_conj hu,one_mul]

theorem fixed_square (hh : 0<h) (hc : c∈roots h) (hx : x∈Phase.lift h X) :
    reflection c x=x ↔ x^2=c := by
  have hu := s.unit.lifted hh _ hx
  rw [reflection_apply (unit_ne (roots_unit hh hc)),
    ←inv_eq_of_mul_eq_one_right (unit_conj hu),←div_eq_mul_inv,div_eq_iff (unit_ne hu),sq,eq_comm]

theorem central_vertex (hh : 0<h) (hc : c∈roots h) (hx : x∈Phase.lift h X)
    (he : reflection c x=x) : Odd X.card ∧ x∈roots h := by
  have hw : (x^h)^2=1 := by
    rw [←pow_mul,mul_comm h,pow_mul,(s.fixed_square hh hc hx).mp he,(mem_roots hh).mp hc]
  obtain ⟨ho,hx'⟩ := s.fixed _ ((mem_lift hh).mp hx) hw
  exact ⟨ho,(mem_roots hh).mpr hx'⟩

theorem central_layer (hh : 0<h) (ho : Odd X.card) :
    roots h⊆Phase.lift h X := by
  intro x hx
  rw [mem_lift hh,(mem_roots hh).mp hx]
  exact s.middle ho

theorem no_centre (hh : 0<h) (hc : c∈roots h) (hk : ¬Odd X.card) (n : ℕ) :
    (Phase.fixedSets (Phase.lift h X) n (reflection c)).card=noFix (X.card*h) n := by
  have hf : ∀ x∈Phase.lift h X, reflection c x≠x :=
    fun _ hx he => hk (s.central_vertex hh hc hx he).1
  rw [(s.mirror hh hc).free hf,card_lift hh s.unit]

theorem one_centre (hh : Odd h) (hc : c∈roots h) (hk : Odd X.card) (hn : 0<n) :
    (Phase.fixedSets (Phase.lift h X) n (reflection c)).card=oneFix (X.card*h) n := by
  have hp := hh.pos
  let y := c^((h+1)/2)
  have hy : y∈roots h := power_root hp ((mem_roots hp).mp hc) _
  have hy' := s.central_layer hp hk hy
  have he : y^2=c := by
    unfold y
    rw [←pow_mul,show (h+1)/2*2=h+1 by rw [Nat.odd_iff] at hh;omega,pow_succ,
      (mem_roots hp).mp hc,one_mul]
  have hs : ∀ z∈Phase.lift h X, reflection c z=z → z=y := by
    intro z hz he'
    have ht := (s.central_vertex hp hc hz he').2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (((s.fixed_square hp hc hz).mp he').trans he.symm)
      with h'|rfl
    · exact h'
    rw [mem_roots hp,hh.neg_pow,(mem_roots hp).mp hy] at ht
    norm_num at ht
  rw [(s.mirror hp hc).single hy' ((s.fixed_square hp hc hy').mpr he) hs hn,
    card_lift hp s.unit]

theorem two_centres (hl : 0<q) (hc : c∈roots (2*q)) (hs : c∈roots q)
    (hk : Odd X.card) (hn : 2≤n) :
    (Phase.fixedSets (Phase.lift (2*q) X) n (reflection c)).card=
      twoFix (X.card*(2*q)) n := by
  have hp : 0<2*q := by omega
  obtain ⟨x,hx,he⟩ := Turn.Neck.square_root hl hs
  have hy : -x∈roots (2*q) := by
    rw [mem_roots hp,(even_two_mul q).neg_pow];exact (mem_roots hp).mp hx
  have hne : x≠-x := fun h => unit_ne (roots_unit hp hx) (neg_eq_self.mp h.symm)
  have hv : ∀ z∈Phase.lift (2*q) X, reflection c z=z → z=x ∨ z= -x := by
    intro z hz hz'
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (((s.fixed_square hp hc hz).mp hz').trans he.symm)
  have hx' := s.central_layer hp hk hx
  have hy' := s.central_layer hp hk hy
  rw [(s.mirror hp hc).pair hx' hy' hne ((s.fixed_square hp hc hx').mpr he)
    ((s.fixed_square hp hc hy').mpr (by rwa [neg_sq])) hv hn,card_lift hp s.unit]

theorem even_free (hl : 0<q) (hc : c∈roots (2*q)) (hs : c∉roots q) (n : ℕ) :
    (Phase.fixedSets (Phase.lift (2*q) X) n (reflection c)).card=
      noFix (X.card*(2*q)) n := by
  have hp : 0<2*q := by omega
  have hv : ∀ x∈Phase.lift (2*q) X, reflection c x≠x := by
    intro x hx he
    apply hs
    rw [mem_roots hl,←(s.fixed_square hp hc hx).mp he,←pow_mul]
    exact (mem_roots hp).mp (s.central_vertex hp hc hx he).2
  rw [(s.mirror hp hc).free hv,card_lift hp s.unit]

theorem mirror_sum (hh : 0<h) (hn : 2≤n) :
    (∑ c∈roots h, (Phase.fixedSets (Phase.lift h X) n (reflection c)).card)=
      longMirror X.card h n := by
  rw [longMirror]
  split
  · rename_i hk
    split
    · rename_i ho
      exact (sum_const_nat fun _ hc => s.one_centre ho hc hk (by omega : 0<n)).trans
        (by rw [card_roots hh])
    rename_i ht
    obtain ⟨l,rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ht)
    have hl : 0<l := by omega
    have hs := (down_roots hl hh).mpr (dvd_mul_left ..)
    rw [←sum_sdiff hs,add_comm,show 2*l/2=l by omega,mul_add]
    congr 1
    · exact (sum_const_nat fun _ hc => s.two_centres hl (hs hc) hc hk hn).trans
        (by rw [card_roots hl])
    exact (sum_const_nat fun _ hc => s.even_free hl
      (mem_sdiff.mp hc).1 (mem_sdiff.mp hc).2 n).trans
      (by rw [card_sdiff_of_subset hs,card_roots hh,card_roots hl,show 2*l-l=l by omega])
  rename_i hk
  exact (sum_const_nat fun _ hc => s.no_centre hh hc hk n).trans
    (by rw [card_roots hh])

end Axis

end Directions.Corona
