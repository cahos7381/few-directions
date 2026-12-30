/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuRadius
public import Lift30.Torsion.FuWeighted
public import Lift30.Torsion.FuReduce

/-!
# The unshifted and shifted odd layers in the equality case
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord Polar
open scoped ComplexConjugate
variable {p q x y s t : ℂ} {h m : ℕ} {U : Finset ℂ}

variable {V : Finset ℂ} {e : ℂ} {N : ℕ}

structure RealHits (p : ℂ) (V : Finset ℂ) : Prop where
  real : conj p = p
  nz : p ≠ 0
  off : ‖p‖ ≠ 1
  size : V.card = 12
  unit : ∀ x ∈ V, ‖x‖ = 1
  partner : ∀ x ∈ V, Chord.partner p x ∈ V
  proper : ∀ x ∈ V, Chord.partner p x ≠ -x
  reflect : ∀ x ∈ V, x⁻¹ ∈ V

theorem real_hits (hh : 0 < h) (hr : conj p = p) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hc : (ends h p).card = 14) : RealHits p (hits h p) := by
  have hn := ends_gap hh hp ho
  have hl := twelve hh hp ho
  refine ⟨hr,hp,ho,by omega,fun x hx => roots_unit hh (mem_hits.mp hx).1,
    fun x hx => (swap_hit hh ho hx).1,fun x hx => (mem_hits.mp hx).2.2,?_⟩
  intro x hx
  obtain ⟨hu,hv,hd⟩ := mem_hits.mp hx
  have inv_root {z : ℂ} (hz : z ∈ roots h) : z⁻¹ ∈ roots h := by
    rw [mem_roots hh,inv_pow,(mem_roots hh).mp hz,inv_one]
  have he := reflected hp (unit_ne (roots_unit hh hu)) (unit_ne (roots_unit hh hv))
    (hit_chord hh ho hx)
  rw [hr,div_self hp,one_div,one_div] at he
  rw [mem_hits,he.partner_eq (roots_unit hh (inv_root hu)) ho,← inv_neg]
  exact ⟨inv_root hu,inv_root hv,inv_injective.ne hd⟩

theorem RealHits.rotate (a : RealHits p V) (hh : 0 < h)
    (he : ∀ x ∈ V, x^h = e) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ 8 < (hits h (u*p)).card ∧ ∀ x ∈ V, u*x ∈ hits h (u*p) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < V.card by rw [a.size]; decide)
  let u := v⁻¹
  have hv' := a.unit v hv
  have hu : ‖u‖ = 1 := by rw [show u = v⁻¹ from rfl,norm_inv,hv',inv_one]
  have hq : ‖u*p‖ ≠ 1 := by rw [norm_mul,hu,one_mul]; exact a.off
  have hmem (x) (hx : x ∈ V) : u*x ∈ roots h := by
    rw [mem_roots hh,mul_pow,he x hx,← he v hv,← mul_pow]
    simp [u,unit_ne hv']
  have hi (x) (hx : x ∈ V) : u*x ∈ hits h (u*p) := by
    have hr := Solo.rotate_through hu (through_partner (a.unit x hx) a.off)
    rw [mem_hits,hr.partner_eq (roots_unit hh (hmem x hx)) hq,← mul_neg]
    exact ⟨hmem x hx,hmem _ (a.partner x hx),(mul_right_injective₀ (unit_ne hu)).ne (a.proper x hx)⟩
  have hle := card_le_card_of_injOn (u*·) hi (mul_right_injective₀ (unit_ne hu)).injOn
  rw [a.size] at hle
  exact ⟨u,hu,by omega,hi⟩

theorem RealHits.half (a : RealHits p V) (hm : 0 < m) (ho : Even m)
    (he : ∀ x ∈ V, x^(2*m) = e) :
    ∃ s : ℂ, Sign s ∧ ∀ x ∈ V, x^m = s := by
  obtain ⟨u,hu,hs,hv⟩ := a.rotate (by omega) he
  have hq : ‖u*p‖ ≠ 1 := by rw [norm_mul,hu,one_mul]; exact a.off
  obtain ⟨t,ht⟩ := same_coset hm ho hq hs
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by rw [a.size]; decide)
  have hp (y) (hy : y ∈ V) : y^m = x^m := by
    apply mul_left_cancel₀ (pow_ne_zero m (unit_ne hu))
    rw [← mul_pow,← mul_pow,(ht _ (hv y hy)).1,(ht _ (hv x hx)).1]
  have hi := hp _ (a.reflect x hx)
  rw [inv_pow] at hi
  have hn := pow_ne_zero m (unit_ne (a.unit _ hx))
  refine ⟨_,sq_eq_one_iff.mp ?_,hp⟩
  calc
    (x^m)^2 = x^m * (x^m)⁻¹ := by rw [hi,sq]
    _ = 1 := mul_inv_cancel₀ hn

theorem RealHits.layers (a : RealHits p V) (hh : 0 < h) (he : ∀ x ∈ V, x^h = e)
    (hs : Sign e) (hd : h ∣ N) (hd' : e = -1 → 2*h ∣ N) :
    ∃ m : ℕ, (2*m ∣ N ∧ Normal m 1 p V) ∨ (4*m ∣ N ∧ Normal m (-1) p V) := by
  induction h using Nat.strong_induction_on generalizing e with
  | ind h ih =>
    rcases Nat.even_or_odd h with ho|ho
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp ho
      rcases Nat.even_or_odd m with hm|hm
      · obtain ⟨s,hs',hp⟩ := a.half (by omega) hm he
        exact ih m (by omega) (by omega) hp hs' (dvd_trans (dvd_mul_left m 2) hd) (fun _ => hd)
      have hv : Normal m e p V := ⟨hm,a.real,a.nz,a.off,a.size,he,a.partner,a.proper,a.reflect⟩
      rcases hs with rfl|rfl
      · exact ⟨m,Or.inl ⟨hd,hv⟩⟩
      exact ⟨m,Or.inr ⟨by rw [show 4*m = 2*(2*m) by omega]; exact hd' rfl,hv⟩⟩
    obtain ⟨u,hu,hc,_⟩ := a.rotate hh he
    have hq : ‖u*p‖ ≠ 1 := by rw [norm_mul,hu,one_mul]; exact a.off
    have := odd_bound ho (mul_ne_zero (unit_ne hu) a.nz) hq
    omega

theorem layers (hh : 0 < h) (hr : conj p = p) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hc : (ends h p).card = 14) :
    ∃ m : ℕ, (2*m ∣ h ∧ Normal m 1 p (hits h p)) ∨
      (4*m ∣ h ∧ Normal m (-1) p (hits h p)) :=
  (real_hits hh hr hp ho hc).layers hh
    (fun _ hx => (mem_roots hh).mp (mem_hits.mp hx).1)
    (Or.inl rfl) dvd_rfl (by norm_num)

end Directions.BandGap.Lift.Fu
