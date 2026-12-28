module

public import Directions.NearMinimum.RimRigid

/-!
# Independent sign choices

The k-th power map identifies the cosets of H_k in H_a with H_(a/k).
The upper half-plane chooses one root in each nontrivial inverse pair.
A set of these roots specifies the upper cosets with negative signs.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon

variable {a k : ℕ} {x y d b : ℂ} {f g : ℂ → Bool} {D : Finset ℂ}

theorem Step.odd_quotient (h : Step a d k) : Odd (a/k) :=
  (Nat.odd_mul.mp (show Odd (k*(a/k)) by rw [Nat.mul_div_cancel' h.dvd]; exact h.odd)).2

theorem Step.as_root (h : Step a d k) (hx : x ∈ roots a) : x^k ∈ roots (a/k) := by
  rw [mem_roots h.odd_quotient.pos,← pow_mul,Nat.mul_div_cancel' h.dvd]
  exact (mem_roots h.odd.pos).mp hx

def liftRoot (k : ℕ) (x : ℂ) : ℂ :=
  if h : 0 < k ∧ x ≠ 0 then (Phase.root_exists h.1 h.2).choose else 0

theorem Step.lift_pow (h : Step a d k) (hx : x ∈ upper (a/k)) : (liftRoot k x)^k = x := by
  have hv := unit_ne (roots_unit h.odd_quotient.pos (top_mem hx))
  rw [liftRoot,dite_eq_left (And.intro h.smallOdd.pos hv)]
  exact (Phase.root_exists h.smallOdd.pos hv).choose_spec

theorem Step.lift_mem (h : Step a d k) (hx : x ∈ upper (a/k)) :
    liftRoot k x ∈ roots a ∧ (liftRoot k x)^k ≠ 1 := by
  refine ⟨(mem_roots h.odd.pos).mpr ?_,by rw [h.lift_pow hx];exact top_ne hx⟩
  rw [← Nat.mul_div_cancel' h.dvd,pow_mul,h.lift_pow hx]
  exact (mem_roots h.odd_quotient.pos).mp (top_mem hx)

def assign (d : ℂ) (k : ℕ) (D : Finset ℂ) (z : ℂ) : Bool :=
  if z^k = 1 then localSign d k z
  else if 0 < (z^k).im then decide (z^k ∉ D) else decide ((z^k)⁻¹ ∈ D)

theorem Step.assign_signs (h : Step a d k) (D : Finset ℂ) : Signs k d a (assign d k D) := by
  constructor
  · intro x hx
    rw [assign,ite_eq_left ((mem_roots h.smallOdd.pos).mp hx)]
  · intro x _ y _ hn he
    simp only [assign,← he,hn,ite_false]
  intro x hx hn
  have ht : x^k ∈ puncture (a/k) := mem_erase.mpr ⟨hn,h.as_root hx⟩
  have hi := inv_im h.odd_quotient ht
  rw [assign,ite_eq_right hn,assign,inv_pow,ite_eq_right (fun e => hn (inv_eq_one.mp e)),
    hi,inv_inv]
  rcases (im_ne h.odd_quotient ht).lt_or_gt with hv|hv
  · rw [ite_eq_right (not_lt.mpr hv.le),ite_eq_left (neg_pos.mpr hv)]
    simp
  rw [ite_eq_left hv,ite_eq_right (not_lt.mpr (neg_nonpos.mpr hv.le))]
  simp

theorem Step.assigned (h : Step a d k) (D : Finset ℂ) : Normal a d (assign d k D) :=
  (h.assign_signs D).normal h

theorem Step.assign_lift (h : Step a d k) (hx : x ∈ upper (a/k)) (D : Finset ℂ) :
    assign d k D (liftRoot k x) = true ↔ x ∉ D := by
  rw [assign,h.lift_pow hx,ite_eq_right (top_ne hx),ite_eq_left (mem_filter.mp hx).2,decide_eq_true_eq]

theorem Normal.agree (hf : Normal a d f) (hg : Normal a d g) (h : Step a d k)
    (he : ∀ x ∈ upper (a/k), f (liftRoot k x) = g (liftRoot k x)) :
    ∀ z ∈ roots a, f z = g z := by
  have hl (x) (hx : x ∈ roots a) (ht : x^k ∈ upper (a/k)) : f x = g x := by
    have h1 := top_ne ht
    have h2 := (h.lift_mem ht).1
    have h3 := (h.lift_pow ht).symm
    rw [hf.constant h hx h2 h1 h3,hg.constant h hx h2 h1 h3,he _ ht]
  intro z hz
  by_cases hn : z^k = 1
  · have hy := (mem_roots h.smallOdd.pos).mpr hn
    rw [hf.local_eq h hy,hg.local_eq h hy]
  have ht : z^k ∈ puncture (a/k) := mem_erase.mpr ⟨hn,h.as_root hz⟩
  rcases choose_upper h.odd_quotient ht with hu|hu
  · exact hl _ hz hu
  have hi := hl _ (inv_mem_roots h.odd.pos hz) (by rwa [inv_pow])
  rw [Bool.eq_not_of_ne ((hf.signs h).opposite _ hz hn),
    Bool.eq_not_of_ne ((hg.signs h).opposite _ hz hn),hi]

theorem same_shape (he : ∀ z ∈ roots a, f z = g z) : shape a f = shape a g := by
  unfold shape boundary
  rw [image_congr (show ∀ x ∈ roots a, pick f x = pick g x from
    fun x hx => by simp only [pick,he x hx])]

theorem parameterize (h : Step a d k) (hf : Normal a d f)
    (hb : (upper (a/k)).Nonempty → b ∈ upper (a/k)) :
    ∃ D ⊆ (upper (a/k)).erase b,
      affineClass (shape a (assign d k D)) = affineClass (shape a f) := by
  obtain ⟨g,hg,hfix,he⟩ : ∃ g, Normal a d g ∧
      (b ∈ upper (a/k) → g (liftRoot k b) = true) ∧
      affineClass (shape a g) = affineClass (shape a f) := by
    by_cases ht : b ∈ upper (a/k)
    · obtain ⟨g,hg,hfix,he⟩ := hf.fix_sign h (h.lift_mem ht).1 (h.lift_mem ht).2
      exact ⟨g,hg,fun _ => hfix,he⟩
    exact ⟨f,hf,fun hh => (ht hh).elim,rfl⟩
  let D := (upper (a/k)).filter (fun u => g (liftRoot k u) = false)
  have hs : D ⊆ (upper (a/k)).erase b := by
    intro x hx
    obtain ⟨hx',hv⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun e => by rw [e,hfix (hb ⟨_,hx'⟩)] at hv; contradiction,hx'⟩
  have ha := hg.agree (h.assigned D) h (by
    intro x hx
    rw [Bool.eq_iff_iff,h.assign_lift hx]
    simp [D,hx])
  exact ⟨D,hs,by rwa [← same_shape ha]⟩

end EvenRim

end Directions
