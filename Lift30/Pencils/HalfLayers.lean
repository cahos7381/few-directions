/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfCosts

/-!
# The cost of one and two circular layers at a half-integer threshold
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open Chord LinearBound

variable {D h : ℕ} {P A U V : Finset ℂ} {g : ℂ}

/-- A normalized circular core with all D possible nonzero antipodal
classes represented. An incomplete pair is allowed. -/
structure Circular (P A : Finset ℂ) (D : ℕ) : Prop where
  core : Principal P A (fun z => ‖z‖=1) (D+1)
  count : (((P \ A).erase 0).image symmetry).card = D

namespace Circular
variable (c : Circular P A D)
include c

theorem size : P.card ≤ A.card+2*D+1 := by simpa using c.core.bound

theorem costs {u v : ℕ} (hh : 0<h) (hu : U.card≤u) (hv : V.card≤v)
    (ha : ∀ x∈A, x^h∈U) (hb : ∀ z∈codes A, (-z)^h∈V)
    (hi : Set.InjOn (fun x : ℂ => x^2) ↑U) :
    (codes A).card + D*A.card + 28*u^2*D ≤
      (codes P).card + (12*u*v+2)*D + 28*u^2*D^2 := by
  obtain ⟨I,hs,hI,hc⟩ := representatives _ c.count.ge
  have ht (p) (hp : p∈I) : p∈P ∧ p≠0 ∧ ‖p‖≠1 :=
    ⟨(mem_sdiff.mp (mem_erase.mp (hs hp)).2).1,(mem_erase.mp (hs hp)).1,
      c.core.offCurve _ (mem_erase.mp (hs hp)).2⟩
  have hf (p) (hp : p∈I) : A.image (fan p) ⊆ codes P := by
    apply image_subset_iff.mpr
    exact fun x hx => code_sub_mem (c.core.sub hx) (ht p hp).1
      (fun e => (ht p hp).2.2 (e ▸ c.core.onCurve _ hx))
  have h := budget (fun _ => A) hh hu hv
    (fun _ _ x hx => ⟨c.core.onCurve x hx,ha x hx⟩) hb hi
    (fun p hp => (ht p hp).2) hI (fun _ _ => Subset.refl _) (codes_mono c.core.sub) hf
  rw [sum_const,smul_eq_mul,hc] at h
  exact h

theorem folded (hh : 0<h) (ha : A⊆roots h) :
    (codes A).card+D*A.card+14*D ≤ (codes P).card+28*D^2 := by
  have hb (z) (hz : z∈codes A) : (-z)^h∈({1} : Finset ℂ) := by
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hz
    rw [code_chord (c.core.onCurve x hx) (c.core.onCurve y hy) hxy,neg_neg,mem_singleton]
    exact (mem_roots hh).mp (mul_mem_roots hh (ha hx) (ha hy))
  have ht := c.costs hh (U:={1}) (u:=1) (v:=1) (by simp) (by simp)
    (fun _ hx => mem_singleton.mpr ((mem_roots hh).mp (ha hx))) hb
    (fun _ hx _ hy _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  omega

theorem single (hh : 0<h) (ha : OneLayer A h) :
    h+D*A.card+14*D ≤ (codes P).card+28*D^2 := by
  rw [←ha.card hh]
  exact c.folded hh ha.sub

theorem double (hh : 0<h) (ha : TwoLayers A h g) :
    3*h+D*A.card+38*D ≤ (codes P).card+112*D^2 := by
  let U : Finset ℂ := {1,g^h}
  let V : Finset ℂ := {1,g^h,(g^h)^2}
  have hi : Set.InjOn (fun x : ℂ => x^2) ↑U := by
    intro x hx y hy he
    simp only [U,mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all only [one_pow,ha.square,
      Ne.symm ha.square]
  have hg := unit_ne (c.core.onCurve _ ha.mem)
  have hs (x) (hx : x∈A) : x^h∈U := by
    rcases mem_union.mp (ha.sub hx) with h|h
    · exact mem_insert.mpr (Or.inl ((mem_roots hh).mp h))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((mem_layer hh hg).mp h)))
  have ht (z) (hz : z∈codes A) : (-z)^h∈V := by
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hz
    rw [code_chord (c.core.onCurve x hx) (c.core.onCurve y hy) hxy,neg_neg,mul_pow]
    have hx' := hs _ hx
    have hy' := hs _ hy
    simp only [U,mem_insert,mem_singleton] at hx' hy'
    rcases hx' with h₁|h₁ <;> rcases hy' with h₂|h₂ <;> simp [V,h₁,h₂,sq]
  have hb := c.costs hh (u:=2) (v:=3) card_le_two
    ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)) hs ht hi
  rw [ha.card] at hb
  omega

theorem double_torsion {k : ℕ} (hh : 0<h) (ha : TwoLayers A h g)
    (hk : 0<k) (hg : g^k=1) :
    3*h+D*A.card+14*D ≤ (codes P).card+28*D^2 := by
  rw [←ha.card]
  apply c.folded (mul_pos hh hk)
  intro x hx
  have hn := unit_ne (c.core.onCurve _ ha.mem)
  rw [mem_roots (mul_pos hh hk),pow_mul]
  rcases mem_union.mp (ha.sub hx) with h|h
  · rw [(mem_roots hh).mp h,one_pow]
  rw [(mem_layer hh hn).mp h,←pow_mul,Nat.mul_comm,pow_mul,hg,one_pow]

theorem double_gap (hh : 0<h) (ha : TwoLayers A h g) :
    (2*D+3)*P.card + 68*D ≤ 2*(codes P).card + 228*D^2 + 3 := by
  have hs := ha.size hh (unit_ne (c.core.onCurve _ ha.mem))
  linarith only [c.double hh ha,hs,Nat.mul_le_mul_left (2*D+3) c.size]

theorem double_torsion_gap {k : ℕ} (hh : 0<h) (ha : TwoLayers A h g)
    (hk : 0<k) (hg : g^k=1) :
    (2*D+3)*P.card + 20*D ≤ 2*(codes P).card + 60*D^2 + 3 := by
  have hs := ha.size hh (unit_ne (c.core.onCurve _ ha.mem))
  linarith only [c.double_torsion hh ha hk hg,hs,Nat.mul_le_mul_left (2*D+3) c.size]

end Circular
end HalfFan

end Directions.BandGap.Lift

