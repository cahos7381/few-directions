module

public import Directions.NearMinimum.PhaseMotions
public import Directions.Occupancy.DivisorFormula

/-!
# The cycle lengths on a full template

A rotation by a root of order d has N/d orbits of size d. The
reflection coefficients have N-th power −1 and cannot be squares of
vertices. Every reflection thus has N/2 orbits of size two.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Symmetry Complex
open scoped ComplexConjugate

variable {N h t : ℕ} {S : Finset ℂ} {c x : ℂ}

theorem Template.flip_unit (hS : Template S N h) (hc : c ∈ layer h (-target N)) :
    ‖c‖ = 1 := layer_unit hS.properties.1.pos (by rw [norm_neg,hS.target_unit]) hc

theorem Template.rotation_pow (hS : Template S N h) (hc : c ∈ roots h) : c^N = 1 := by
  obtain ⟨b,hb⟩ := hS.properties.2
  rw [hb,pow_mul,(mem_roots hS.properties.1.pos).mp hc,one_pow]

theorem Template.flip_pow (hS : Template S N h) (hc : c ∈ layer h (-target N)) :
    c^N = -1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  rw [mul_pow,hS.even.neg_pow,hS.negative hS.gap,hS.rotation_pow hz,mul_one]

theorem Template.flip_inj (hS : Template S N h) :
    Set.InjOn reflection (layer h (-target N)) := by
  intro x hx y hy he
  have h := congrArg (fun F : PlaneMap => F 1) he
  simpa only [reflection_apply (unit_ne (hS.flip_unit hx)),
    reflection_apply (unit_ne (hS.flip_unit hy)),map_one,mul_one] using h

open scoped Classical in
theorem Template.action_disjoint (hS : Template S N h) :
    Disjoint ((roots h).image rotation) ((layer h (-target N)).image reflection) := by
  refine disjoint_left.mpr fun F h1 h2 => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
  obtain ⟨y,hy,he⟩ := mem_image.mp h2
  have ht := congrArg (fun F : PlaneMap => F 1) he
  simp only [reflection_apply (unit_ne (hS.flip_unit hy)),
    rotation_apply (unit_ne (roots_unit hS.properties.1.pos hx)),map_one,mul_one] at ht
  have hv := hS.flip_pow hy
  rw [ht,hS.rotation_pow hx] at hv
  norm_num at hv

theorem Template.action_card (hS : Template S N h) : (actions N h).card = 2*h := by
  classical
  have hp := hS.properties.1.pos
  rw [actions,card_union_of_disjoint hS.action_disjoint,card_image_of_injOn (rotation_inj hp),
    card_image_of_injOn hS.flip_inj,card_roots hp,card_layer hp (neg_ne_zero.mpr (hS.nz hS.gap)),two_mul]

theorem Template.rotation_uniform (hS : Template S N h) (hc : c ∈ roots h) :
    Cycles.Uniform S (rotation c) (orderOf c) := by
  have hp := hS.properties.1.pos
  have hn := unit_ne (roots_unit hp hc)
  have hd := orderOf_dvd_of_pow_eq_one ((mem_roots hp).mp hc)
  refine ⟨Nat.pos_of_dvd_of_pos hd hp,(rotation c).injective,?_,?_,?_⟩
  · intro z hz
    rw [rotation_apply hn]
    exact hS.stable hc hz
  · intro z _
    change (⇑(rotation c))^[orderOf c] z = z
    rw [iterate_rotate hn,pow_orderOf_eq_one,one_mul]
  intro z hz i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  dsimp only at he
  rw [iterate_rotate hn,iterate_rotate hn] at he
  exact (pow_injOn_Iio_orderOf (x := c)) hi' hj'
    (mul_right_cancel₀ (unit_ne (hS.units _ hz)) he)

theorem Template.flip_free (hS : Template S N h) (hc : c ∈ layer h (-target N))
    (hx : x ∈ S) : reflection c x ≠ x := by
  intro he
  rw [reflection_apply (unit_ne (hS.flip_unit hc))] at he
  have ha : c = x^2 := by
    calc
      c = c*(x*conj x) := by rw [unit_conj (hS.units _ hx),mul_one]
      _ = x*(c*conj x) := by ring
      _ = x^2 := by rw [he,sq]
  have hb := hS.flip_pow hc
  rw [ha,← pow_mul,(mem_roots hS.twice).mp (hS.sub hx)] at hb
  norm_num at hb

theorem Template.flip_uniform (hS : Template S N h) (hc : c ∈ layer h (-target N)) :
    Cycles.Uniform S (reflection c) 2 := by
  have hu := hS.flip_unit hc
  have hn := unit_ne hu
  refine ⟨by decide,(reflection c).injective,?_,?_,?_⟩
  · intro x hx
    exact (hS.flip_image hc).subset (mem_image_of_mem _ hx)
  · intro z _
    change reflection c (reflection c z) = z
    rw [reflection_apply hn,reflection_apply hn,map_mul,conj_conj,← mul_assoc,unit_conj hu,one_mul]
  intro z hz i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hf := hS.flip_free hc hz
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rfl
  · exact (hf he.symm).elim
  · exact (hf he).elim
  · rfl

def fixedSets (S : Finset ℂ) (t : ℕ) (F : PlaneMap) :=
  (powersetCard t S).filter fun D => D.image F = D

def fixedSum (N h t : ℕ) :=
  (∑ d ∈ (h.gcd t).divisors, d.totient * (N/d).choose (t/d)) +
  if 2 ∣ t then h * (N/2).choose (t/2) else 0

def deletionCount (N h t : ℕ) := fixedSum N h t / (2*h)

theorem rotation_total (hh : 0 < h) (N t : ℕ) :
    (∑ c ∈ roots h, Cycles.count N t (orderOf c)) =
    ∑ d ∈ (h.gcd t).divisors, d.totient * (N/d).choose (t/d) := by
  have hm (c) (hc : c ∈ roots h) : orderOf c ∈ h.divisors :=
    Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one ((mem_roots hh).mp hc),hh.ne'⟩
  rw [← sum_fiberwise_of_maps_to (g := orderOf) hm (fun c => Cycles.count N t (orderOf c))]
  have hg := Nat.gcd_pos_of_pos_left t hh
  have hs := Nat.divisors_subset_of_dvd hh.ne' (Nat.gcd_dvd_left h t)
  calc
    _ = ∑ d ∈ h.divisors, d.totient * Cycles.count N t d := by
      refine sum_congr rfl fun d hd => ?_
      rw [← roots_of_order hh (Nat.mem_divisors.mp hd).1]
      exact sum_const_nat (fun c hc => by rw [(mem_filter.mp hc).2])
    _ = ∑ d ∈ (h.gcd t).divisors, d.totient * Cycles.count N t d := by
      symm
      apply sum_subset hs
      intro d hd hn
      have hdt : ¬d ∣ t := fun hdt => hn (Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd_iff.mpr ⟨(Nat.mem_divisors.mp hd).1,hdt⟩,hg.ne'⟩)
      rw [Cycles.count,ite_eq_right hdt,mul_zero]
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      rw [Cycles.count,ite_eq_left (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1).2]

theorem Template.fixed_total (hS : Template S N h) (t : ℕ) :
    ∑ F ∈ actions N h, (fixedSets S t F).card = fixedSum N h t := by
  classical
  have hp := hS.properties.1.pos
  rw [actions,sum_union hS.action_disjoint,sum_image (rotation_inj hp),sum_image hS.flip_inj,
    fixedSum,← rotation_total hp]
  congr 1
  · refine sum_congr rfl fun c hc => ?_
    simpa only [fixedSets,hS.size] using (hS.rotation_uniform hc).fixed_count t
  refine Eq.trans (b := (layer h (-target N)).card * Cycles.count N t 2) ?_ ?_
  · apply sum_const_nat
    intro c hc
    simpa only [fixedSets,hS.size] using (hS.flip_uniform hc).fixed_count t
  rw [card_layer hp (neg_ne_zero.mpr (hS.nz hS.gap)),Cycles.count]
  split <;> simp

end Phase

end Directions
