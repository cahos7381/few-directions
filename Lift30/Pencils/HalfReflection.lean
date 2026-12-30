/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfStrands
public import Lift30.Torsion.FuMaps

/-!
# Reflecting only the cubic component of the lifted roots
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {F G : Form} {u r w : ℂ}

theorem split_galois (hd : 0<d) (hc : Nat.Coprime 6 d) :
    ∃ σ : ℂ ≃+* ℂ, (∀ x∈roots d,σ x=x) ∧ (∀ w∈roots 3,σ w=w^2) := by
  have h₃ := (Nat.prime_three.coprime_iff_not_dvd).mp
    (Nat.Coprime.of_dvd_left (by decide : 3∣6) hc)
  have ht : d%3≠0 := fun h => h₃ (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (1+k*d)%3=2 := by
    rcases (show d%3=1 ∨ d%3=2 by omega) with h|h
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  have hj : Nat.Coprime (1+k*d) (3*d) := by
    apply Nat.Coprime.mul_right
    · exact ((Nat.prime_three.coprime_iff_not_dvd).mpr
        (fun h => by have := Nat.mod_eq_zero_of_dvd h;omega)).symm
    rw [Nat.coprime_add_mul_right_left];exact Nat.coprime_one_left _
  obtain ⟨σ,hσ⟩ := power_galois (by omega) hj
  refine ⟨σ,fun x hx => ?_,fun w hw => ?_⟩
  · have he := (mem_roots hd).mp hx
    have hp : x∈roots (3*d) := by rw [mem_roots (by omega),mul_comm,pow_mul,he,one_pow]
    rw [hσ _ hp,pow_add,mul_comm k d,pow_mul,he,one_pow,pow_one,mul_one]
  have he := (mem_roots (by decide)).mp hw
  have hp : w∈roots (3*d) := by rw [mem_roots (by omega),pow_mul,he,one_pow]
  have hs : 1+k*d=2+3*((1+k*d)/3) := by omega
  rw [hσ _ hp,hs,pow_add,pow_mul,he,one_pow,mul_one]

theorem Strands.reflect (h : Strands d F) :
    ∃ G : Form,G.Proper ∧ ∀ w∈roots 3,∀ u∈roots d,
      (Reads d F (w*u) → G.Holds (w*u) (w^2*u)) ∧
      (Reads d F (-(w*u)) → G.Holds (-(w*u)) (-(w^2*u))) := by
  obtain ⟨σ,h₁,h₂⟩ := split_galois h.pos h.coprime
  let G := compose (gal σ F) (swap F)
  have he {z : ℂ} (hz : Reads d F z) : G.Holds z (σ z) := by
    obtain ⟨x,hx,ha⟩ := hz
    have hr := gal_holds σ ha
    rw [h₁ x hx] at hr
    exact compose_holds (swap_iff.mpr ha) hr
  refine ⟨G,compose_proper (swap_proper h.proper) (gal_proper σ h.proper),
    fun w hw u hu => ⟨fun ha => ?_,fun ha => ?_⟩⟩
  · simpa only [map_mul,h₂ _ hw,h₁ _ hu] using he ha
  simpa only [map_mul,map_neg,h₂ _ hw,h₁ _ hu] using he ha

theorem square_line (hw : w∈roots 3) (h : G.Holds (w*u) (w^2*u)) :
    G.a*u^2+(G.b*w^2-G.c*w)*u-G.d=0 := by
  unfold Form.Holds at h
  linear_combination h - G.a*u^2*((mem_roots (by decide)).mp hw)

theorem paired_line (hw : w∈roots 3) (hn : u≠ -r)
    (h : G.Holds (w*u) (w^2*u)) (h' : G.Holds (-(w*r)) (-(w^2*r))) :
    G.a*(u-r)=G.c*w-G.b*w^2 ∧ G.a*(u*r)=G.d := by
  have hp := square_line hw h
  have hq := square_line (u:= -r) hw (by rw [mul_neg,mul_neg];exact h')
  have hs : G.a*(u-r)=G.c*w-G.b*w^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hp - hq
  exact ⟨hs,by linear_combination hp - u*hs⟩

end Residue
end HalfFan

end Directions.BandGap.Lift

