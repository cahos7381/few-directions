module

public import Addenda.Configurations.Bands28Count
public import Directions.NearMinimum.PhaseMobius

/-!
# A prescribed polygon with one missing direction class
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

def hole (k : ℕ) (d : ℂ) := (roots (2*k)).erase d

theorem double_root (hk : 0<k) (hd : d^k=-1) : d∈roots (2*k) := by
  rw [mem_roots (by omega),pow_mul',hd]
  norm_num

theorem hole_size (hk : 0<k) (hd : d∈roots (2*k)) :
    (hole k d).card+1=2*k := by
  rw [hole,card_erase_add_one hd,card_roots (by omega)]

theorem hole_unit (hk : 0<k) (d : ℂ) : UnitSet (hole k d) :=
  fun _ hz => roots_unit (by omega : 0<2*k) (mem_erase.mp hz).2

theorem hole_rigid (hk : 0<k) (hd : d∈roots (2*k)) :
    RigidChoice (hole k d) := by
  have h : 0 < 2*k := by omega
  intro c hc
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(hole k d).card by have := hole_size hk hd;omega)
  have ht : c∈roots (2*k) := by
    have ht := mul_mem_roots h (mem_erase.mp (hc _ hy)).2
      (inv_mem_roots h (mem_erase.mp hy).2)
    rwa [mul_assoc,mul_inv_cancel₀ (unit_ne (hole_unit hk d _ hy)),mul_one] at ht
  have hn := unit_ne (roots_unit h ht)
  have hb := mul_mem_roots h (inv_mem_roots h ht) hd
  by_contra he
  have hl : c⁻¹*d≠d := by
    intro he'
    exact he (inv_eq_one.mp (mul_right_cancel₀ (unit_ne (roots_unit h hd))
      (he'.trans (one_mul d).symm)))
  exact (mem_erase.mp (hc _ (mem_erase.mpr ⟨hl,hb⟩))).1 (mul_inv_cancel_left₀ hn _)

/-- A fixed point of the forbidden-product involution would make a
selection of k elements impossible. -/
theorem Choice.sign (s : Choice Y k d) : d^k = -1 := by
  have he : (d^k)^2 = (1:ℂ)^2 := by
    rw [←pow_mul,mul_comm k,(mem_roots s.pos).mp s.omitted,one_pow]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left ?_
  intro h
  obtain ⟨z,rfl⟩ := root_exists (by decide : 0<2) (unit_ne (roots_unit s.pos s.omitted))
  have hz : z∈roots (2*k) := (mem_roots s.pos).mpr (by rw [pow_mul,h])
  have ht := s.toggle hz
  rw [pow_two,mul_div_cancel_right₀ _ (unit_ne (roots_unit s.pos hz))] at ht
  exact iff_not_self ht

/-- The additive half-coset ambiguity from taking square roots disappears
automatically, even when the omitted phase has small order. -/
theorem solution_hole (hk : 0<k) (hd : d^k=-1) :
    Solution X (hole k d) ↔ Choice X k d ∧ RigidChoice X := by
  have hp : 0<2*k := by omega
  have hv := double_root hk hd
  have hm := hole_size hk hv
  constructor
  · intro s
    have ht := s.width
    have hs : X.card=k := by omega
    have ha : d∉X*X := by rw [s.labels];exact fun h => (mem_erase.mp h).1 rfl
    have hu : X⊆roots (2*k) := by
      intro x hx
      have hn := unit_ne (s.unit _ hx)
      have hy : x^2∈roots (2*k) :=
        (mem_erase.mp (s.labels.subset (by rw [pow_two];exact mul_mem_mul hx hx))).2
      let b := x⁻¹
      have hb : b≠0 := inv_ne_zero hn
      have hc : Choice (shift b X) k (b^2*d) := by
        refine ⟨hk,?_,?_,by rw [shift_size hb,hs],?_⟩
        · unfold b
          rw [inv_pow]
          exact mul_mem_roots hp (inv_mem_roots hp hy) hv
        · intro z hz
          obtain ⟨y,hy',rfl⟩ := mem_shift.mp hz
          have hz' := (mem_erase.mp (s.labels.subset (mul_mem_mul hx hy'))).2
          have he := mul_mem_roots hp (inv_mem_roots hp hy) hz'
          rwa [←inv_pow,pow_two,mul_assoc,inv_mul_cancel_left₀ hn] at he
        rw [shift_product]
        intro h
        obtain ⟨z,hz,he⟩ := mem_shift.mp h
        exact ha (mul_left_cancel₀ (pow_ne_zero 2 hb) he ▸ hz)
      have hh := hc.sign
      unfold b at hh
      rw [mul_pow,hd,mul_neg,mul_one,neg_inj,←pow_mul,inv_pow] at hh
      exact (mem_roots hp).mpr (inv_eq_one.mp hh)
    have h : Choice X k d := ⟨hk,hv,hu,hs,ha⟩
    exact ⟨h,h.complete.mp s.labels⟩
  rintro ⟨s,hr⟩
  exact ⟨s.unit,s.complete.mpr hr,by rw [s.size,hm]⟩

end Bands
end Directions
