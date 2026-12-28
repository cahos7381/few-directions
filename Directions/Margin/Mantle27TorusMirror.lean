module

public import Directions.Margin.Mantle27TorusFixed

/-!
# An unanchored first coordinate has no reflected pairs
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {A : Frame} {F : Fibre} {S : Finset (ℂ × ℂ)} {h : ℕ}

def mirror (p : ℂ × ℂ) : ℂ × ℂ := (p.1⁻¹,p.2)

theorem mirror_inj : Function.Injective mirror := by
  intro p q h
  simp [mirror] at h
  exact Prod.ext h.1 h.2

theorem mirror_double (hd : ∀ p ∈ S, ∀ q ∈ S, p.1 ≠ q.1⁻¹) :
    (S ∪ S.image mirror).card = S.card*2 := by
  have hu : Disjoint S (S.image mirror) := by
    apply disjoint_left.mpr
    intro p hp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact hd _ hp _ hq rfl
  rw [card_union_of_disjoint hu,card_image_of_injective _ mirror_inj]
  omega

theorem no_mirror (hh : 0 < h) (ha : Arcs S Prod.fst Prod.snd h)
    (hn : ¬ ∀ p ∈ S, p.1 ∈ Directions.roots (4*h)) :
    ∀ p ∈ S, ∀ q ∈ S, p.1 ≠ q.1⁻¹ := by
  intro p hp q hq he
  obtain ⟨u,v,_,_,hsc⟩ := ha.scales
  have hu : u^2 ∈ Directions.roots h := by
    have ht := mul_mem_roots hh (hsc p hp).1 (hsc q hq).1
    have hneq := unit_ne (ha.left q hq)
    rw [he,mul_mul_mul_comm,inv_mul_cancel₀ hneq,mul_one,← sq] at ht
    exact ht
  apply hn
  intro r hr
  have hm := (Directions.mem_roots hh).mp (hsc r hr).1
  have hw := (Directions.mem_roots hh).mp hu
  rw [Directions.mem_roots (by omega),mul_comm 4 h,pow_mul]
  rw [mul_pow] at hm
  rw [← pow_mul,mul_comm 2 h,pow_mul] at hw
  have h₂ : (r.1^h)^2 = 1 := by
    have := congrArg (fun z : ℂ => z^2) hm
    simpa only [mul_pow,hw,one_mul,one_pow] using this
  rw [show 4 = 2*2 by decide,pow_mul,h₂,one_pow]

theorem no_quarter (hh : 0 < h) (ha : Arcs S Prod.fst Prod.snd h)
    (hn : ¬ ∀ p ∈ S, p.1 ∈ Directions.roots (4*h))
    (p : ℂ × ℂ) (hp : p ∈ S) : p.1^2 ≠ -1 := by
  intro he
  obtain ⟨u,v,_,_,hsc⟩ := ha.scales
  have hp4 : p.1^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,he];norm_num
  have hu := (Directions.mem_roots hh).mp (hsc p hp).1
  have hw : u^(4*h) = 1 := by
    have h₁ := congrArg (fun z : ℂ => z^4) hu
    change ((u*p.1)^h)^4 = 1^4 at h₁
    rw [← pow_mul,mul_comm h,pow_mul,mul_pow,hp4,mul_one,one_pow] at h₁
    rw [pow_mul]
    exact h₁
  apply hn
  intro r hr
  have ht := (Directions.mem_roots hh).mp (hsc r hr).1
  rw [Directions.mem_roots (by omega)]
  have h₁ := congrArg (fun z : ℂ => z^4) ht
  change ((u*r.1)^h)^4 = 1^4 at h₁
  rw [← pow_mul,mul_comm h,mul_pow,hw,one_mul,one_pow] at h₁
  exact h₁

end Directions.Biquad
