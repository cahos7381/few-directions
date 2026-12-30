module

public import Addenda.Configurations.OrderChord
public import Addenda.Configurations.OrderFive

/-!
# Layers of new directions over a fixed polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

structure Base (h : ℕ) (p q : ℂ) : Prop where
  pos : 0 < h
  div6 : 6 ∣ h
  field : ∃ z : ℂ, z^h = 1 ∧ p ∈ ℚ⟮z⟯ ∧ q ∈ ℚ⟮z⟯
  realL : conj p = p
  realR : conj q = q
  left : p ≠ 0
  right : q ≠ 0
  off : ‖p‖ ≠ 1
  off' : ‖q‖ ≠ 1
  apart : p^2 ≠ q^2

theorem Base.triple (b : Base h p q) : 0 < 3*h := Nat.mul_pos (by decide) b.pos

theorem Base.swap (b : Base h p q) : Base h q p := by
  obtain ⟨z,hz,hp,hq⟩ := b.field
  exact ⟨b.pos,b.div6,⟨z,hz,hq,hp⟩,b.realR,b.realL,b.right,b.left,b.off',b.off,Ne.symm b.apart⟩

theorem Base.cut (b : Base h p q)
    (hx : ∃ m : ℕ, 0 < m ∧ x^m = 1) (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1)
    (hm : fan p x = fan q y) :
    (x^h = 1 ∧ y^h = 1) ∨
    (x^(3*h) = 1 ∧ y^(3*h) = 1 ∧ (x*y)^h = 1 ∧ triangle p q x y) := by
  obtain ⟨z,hz,hp,hq⟩ := b.field
  exact reduce_six b.pos b.div6 hz hp hq b.realL b.realR b.left b.right
    b.off b.off' b.apart hx hy hm

theorem triple_pow (hx : x^h = 1) : x^(3*h) = 1 := by rw [pow_mul',hx,one_pow]

theorem Base.wheels (b : Base h p q) :
    (wheel 1 p ∩ wheel 1 q).Finite ∧
    (wheel 1 p ∩ wheel 1 q).ncard = (common (3*h) p q).card := by
  apply wheel_count b.triple b.off b.off'
  intro x y hx hy he
  rcases b.cut hx hy he with ⟨hu,hv⟩|⟨hu,hv,_⟩
  · exact ⟨triple_pow hu,triple_pow hv⟩
  exact ⟨hu,hv⟩

theorem Base.unique (b : Base h p q)
    (hx : x^(3*h) = 1) (hy : y^(3*h) = 1) (hne : x^h ≠ 1)
    (he : fan p x = fan p y) : x = y := by
  by_contra hn
  obtain ⟨z,hz,hp,_⟩ := b.field
  exact hne (secant b.div6 hz hp b.realL b.left b.off b.triple (dvd_mul_left h 3) hx hy hn he)

theorem triangle.fan_eq (ht : triangle p q x y)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hr : conj p = p) (hs : conj q = q)
    (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1) : fan p x = fan q y := by
  have ha : -q*x-p*conj y-conj x*y = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (unit_ne hx) (unit_ne hy))
    unfold triangle at ht
    linear_combination -ht - p*x*unit_conj hy - y^2*unit_conj hx
  have hc := congrArg conj ha
  simp only [map_sub,map_mul,map_neg,conj_conj,hr,hs,map_zero] at hc
  rw [←rel_iff hx hy ho ho',rel,hr,hs]
  linear_combination -x*y*(ha-hc)+(q*y-y^2)*unit_conj hx+(x^2-p*x)*unit_conj hy

def extra (h : ℕ) (p q : ℂ) := common (3*h) p q \ common h p q

def target (p q u : ℂ) := -u*(p+q*u)

def branch (h : ℕ) (p q u : ℂ) :=
  (roots (3*h)).filter fun y => y^h ≠ 1 ∧ y^3 = target p q u

def output (h : ℕ) (p q u : ℂ) := (branch h p q u).image (fan q)


theorem Base.mem_branch (b : Base h p q) :
    y ∈ branch h p q u ↔ y^(3*h) = 1 ∧ y^h ≠ 1 ∧ y^3 = target p q u := by
  rw [branch,mem_filter,mem_roots b.triple]

theorem Base.lift (b : Base h p q) (hu : u^h = 1) (hy : y ∈ branch h p q u) :
    ∃ x : ℂ, x^(3*h) = 1 ∧ x^h ≠ 1 ∧ x*y = u ∧ fan p x = fan q y := by
  obtain ⟨hy,hn,ht⟩ := b.mem_branch.mp hy
  let x := u/y
  have ay := pow_unit b.triple hy
  have he : x*y = u := div_mul_cancel₀ _ (unit_ne ay)
  have hx : x^(3*h) = 1 := by rw [show x = u/y by rfl,div_pow,triple_pow hu,hy,div_one]
  have hn' : x^h ≠ 1 := by
    intro hs
    apply hn
    rw [←he,mul_pow,hs,one_mul] at hu
    exact hu
  have hf : triangle p q x y := by
    rw [target,←he] at ht
    unfold triangle
    apply mul_left_cancel₀ (unit_ne ay)
    linear_combination ht
  exact ⟨x,hx,hn',he,hf.fan_eq (pow_unit b.triple hx) ay b.realL b.realR b.off b.off'⟩

theorem Base.mem_extra (b : Base h p q) :
    w ∈ extra h p q ↔ ∃ u : ℂ, u^h = 1 ∧ w ∈ output h p q u := by
  rw [extra,mem_sdiff,mem_common]
  constructor
  · rintro ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,hm⟩⟩,hn⟩
    rw [mem_roots b.triple] at hx hy
    have hne : ¬(x^h = 1 ∧ y^h = 1) := fun h => hn (mem_common.mpr
      ⟨⟨x,(mem_roots b.pos).mpr h.1,rfl⟩,⟨y,(mem_roots b.pos).mpr h.2,hm⟩⟩)
    obtain ⟨_,_,hu,ht⟩ := (b.cut ⟨_,b.triple,hx⟩ ⟨_,b.triple,hy⟩ hm.symm).resolve_left hne
    have hny : y^h ≠ 1 := by
      intro he
      rw [mul_pow,he,mul_one] at hu
      exact hne ⟨hu,he⟩
    exact ⟨x*y,hu,mem_image.mpr ⟨y,b.mem_branch.mpr ⟨hy,hny,ht.cube⟩,hm⟩⟩
  rintro ⟨u,hu,hw⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  obtain ⟨x,hx,hx',_,he⟩ := b.lift hu hy
  refine ⟨⟨⟨x,(mem_roots b.triple).mpr hx,he⟩,⟨y,(mem_roots b.triple).mpr
    (b.mem_branch.mp hy).1,rfl⟩⟩,?_⟩
  intro hn
  obtain ⟨t,ht,ht'⟩ := (mem_common.mp hn).1
  have h₀ := (mem_roots b.pos).mp ht
  exact hx' ((b.unique hx (triple_pow h₀) hx' (he.trans ht'.symm)).symm ▸ h₀)

end Conductor

end Directions
