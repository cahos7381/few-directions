module

public import Directions.NearMinimum.RimCore

/-!
# Solving the two sign constraints

Two reflections generate the subgroup of order k. On it, agreement
with the reference selection propagates through both reflections,
including at fixed points. Off it, neither reflection has a fixed
point, so signs are constant on cosets and inverse cosets disagree.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon

variable {a k : ℕ} {d x y s : ℂ} {f g : ℂ → Bool}

theorem Step.walk (h : Step a d k) {P : ℂ → Prop}
    (hs : ∀ z, P z → P (d^2*z)) (hx : P x) (hy : y ∈ roots k) : P (y*x) := by
  have : NeZero k := ⟨h.smallOdd.pos.ne'⟩
  have hp := h.prim.pow_of_coprime 2 (Nat.coprime_two_left.mpr h.smallOdd)
  obtain ⟨i,_,rfl⟩ := hp.eq_pow_of_pow_eq_one ((mem_roots h.smallOdd.pos).mp hy)
  suffices ∀ i : ℕ, P ((d^2)^i*x) from this i
  intro j
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ',mul_assoc]; exact hs _ ih

theorem agreement (hf : Absent a f s) (hg : Absent a g s)
    (hx : x ∈ roots a) (hy : y ∈ roots a) (he : x*y = s) (ha : f x = g x) : f y = g y := by
  by_cases hne : x = y
  · rwa [← hne]
  rw [Bool.eq_not_of_ne (hf.2 _ hx _ hy hne he).symm,ha,
    Bool.eq_not_of_ne (hg.2 _ hx _ hy hne he).symm]

theorem Absent.restrict (hf : Absent a f s) (h : Step a d k) (hs : s ∈ roots k) :
    Absent k f s :=
  ⟨hs,fun _ hx _ hy => hf.2 _ (h.sub hx) _ (h.sub hy)⟩

theorem Normal.local_eq (hf : Normal a d f) (h : Step a d k) (hx : x ∈ roots k) :
    f x = localSign d k x := by
  have ho := h.smallOdd
  let P : ℂ → Prop := fun z => z ∈ roots k ∧ f z = localSign d k z
  have h1 : P 1 := ⟨one_mem_roots ho.pos,hf.start.trans h.local_one.symm⟩
  have hs : ∀ z, P z → P (d^2*z) := by
    rintro z ⟨hz,he⟩
    have hi := inv_mem_roots ho.pos hz
    have hn := unit_ne (roots_unit ho.pos hz)
    have ha := agreement (hf.first.restrict h (one_mem_roots ho.pos))
      (h.local_absent (Or.inl rfl)) hz hi (mul_inv_cancel₀ hn) he
    have hd := sq_mem ho h.inside
    have hb := mul_mem_roots ho.pos hd hz
    refine ⟨hb,agreement (hf.last.restrict h hd) (h.local_absent (Or.inr rfl)) hi hb ?_ ha⟩
    rw [mul_comm (d^2),inv_mul_cancel_left₀ hn]
  have hv := h.walk hs h1 hx
  rw [mul_one] at hv
  exact hv.2

theorem Normal.at_d (hf : Normal a d f) (h : Step a d k) : f d = true :=
  (hf.local_eq h h.inside).trans h.local_d

theorem Normal.opposite (hf : Normal a d f) (ho : Odd a)
    (hx : x ∈ roots a) (hx' : x ≠ 1) : f x ≠ f x⁻¹ :=
  hf.first.2 _ hx _ (inv_mem_roots ho.pos hx) (inv_ne ho (mem_erase.mpr ⟨hx',hx⟩)).symm
    (mul_inv_cancel₀ (unit_ne (roots_unit ho.pos hx)))

theorem Normal.constant (hf : Normal a d f) (h : Step a d k)
    (hx : x ∈ roots a) (_hy : y ∈ roots a) (hne : x^k ≠ 1) (he : x^k = y^k) : f x = f y := by
  let P : ℂ → Prop := fun z => z ∈ roots a ∧ z^k = x^k ∧ f x = f z
  have h0 : P x := ⟨hx,rfl,rfl⟩
  have ho := h.odd
  have hs : ∀ z, P z → P (d^2*z) := by
    rintro z ⟨hz,hk,hf'⟩
    have hn := unit_ne (roots_unit ho.pos hz)
    have hv := mul_mem_roots ho.pos (sq_mem ho (top_mem hf.top)) hz
    have ht : z ≠ 1 := fun e => hne (hk.symm.trans (by rw [e,one_pow]))
    have hl := hf.opposite ho hz ht
    have hi := inv_mem_roots ho.pos hz
    have hp : z⁻¹*(d^2*z) = d^2 := by rw [mul_comm (d^2),inv_mul_cancel_left₀ hn]
    have ha : z⁻¹ ≠ d^2*z := by
      intro e
      rw [← e,← pow_two] at hp
      have hd := sq_inj ho hi (top_mem hf.top) hp
      apply hne
      rw [← hk,← inv_inv z,hd,inv_pow,h.prim.pow_eq_one,inv_one]
    refine ⟨hv,?_,?_⟩
    · rw [mul_pow,← pow_mul,mul_comm 2,pow_mul,h.prim.pow_eq_one,one_pow,one_mul,hk]
    rw [hf',Bool.eq_not_of_ne hl,Bool.not_eq_iff]
    exact hf.last.2 _ hi _ hv ha hp
  have ht : y/x ∈ roots k := by
    rw [mem_roots h.smallOdd.pos,div_pow,← he,div_self (pow_ne_zero k
      (unit_ne (roots_unit ho.pos hx)))]
  have hv := h.walk hs h0 ht
  rw [div_mul_cancel₀ _ (unit_ne (roots_unit ho.pos hx))] at hv
  exact hv.2.2

structure Signs (k : ℕ) (d : ℂ) (a : ℕ) (f : ℂ → Bool) : Prop where
  local_eq : ∀ x ∈ roots k, f x = localSign d k x
  constant : ∀ x ∈ roots a, ∀ y ∈ roots a, x^k ≠ 1 → x^k = y^k → f x = f y
  opposite : ∀ x ∈ roots a, x^k ≠ 1 → f x ≠ f x⁻¹

theorem Normal.signs (hf : Normal a d f) (h : Step a d k) : Signs k d a f :=
  ⟨fun _ hx => hf.local_eq h hx,fun _ hx _ hy => hf.constant h hx hy,
    fun _ hx hn => hf.opposite h.odd hx (fun he => hn (by rw [he,one_pow]))⟩

theorem Signs.avoid (hf : Signs k d a f) (h : Step a d k) (hs : s = 1 ∨ s = d^2) :
    Absent a f s := by
  have hl := h.local_absent hs
  refine ⟨h.sub hl.1,?_⟩
  intro x hx y hy hne he he'
  have hp := (mem_roots h.smallOdd.pos).mp hl.1
  rw [← he,mul_pow] at hp
  by_cases h1 : x^k = 1
  · have h2 : y^k = 1 := by rwa [h1,one_mul] at hp
    have hx' := (mem_roots h.smallOdd.pos).mpr h1
    have hy' := (mem_roots h.smallOdd.pos).mpr h2
    rw [hf.local_eq _ hx',hf.local_eq _ hy'] at he'
    exact hl.2 _ hx' _ hy' hne he he'
  have h2 : y^k ≠ 1 := fun e => h1 (by rwa [e,mul_one] at hp)
  have hc := hf.constant _ hy _ (inv_mem_roots h.odd.pos hx) h2
    (by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right hp)
  exact hf.opposite _ hx h1 (he'.trans hc)

theorem Signs.normal (hf : Signs k d a f) (h : Step a d k) : Normal a d f :=
  ⟨h.top,(hf.local_eq _ (one_mem_roots h.smallOdd.pos)).trans h.local_one,
    hf.avoid h (Or.inl rfl),hf.avoid h (Or.inr rfl)⟩

end EvenRim

end Directions
