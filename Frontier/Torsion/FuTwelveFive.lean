/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveMixed

/-!
# The product constraint excludes the five and seven decomposition
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {M N : Multiset ℂ} {m : ℕ} {a b e f : ℂ}

theorem five_separate (ha : a^5=1) (hb : b^5=1) (hn : echo a≠echo b) :
    a^7≠b^7 ∧ a^7*b^7≠1 := by
  have hu := root_unit (by decide) ha
  have hv := root_unit (by decide) hb
  constructor
  · intro h
    have ht : (a/b)^5=1 := by rw [div_pow,ha,hb,div_one]
    have he : (a/b)^7=1 := by rw [div_pow,h,div_self (pow_ne_zero _ (unit_ne hv))]
    exact hn (congrArg echo ((div_eq_one_iff_eq (unit_ne hv)).mp
      (coprime_one (by decide : Nat.Coprime 5 7) ht he)))
  intro h
  have ht : (a*b)^5=1 := by rw [mul_pow,ha,hb,mul_one]
  have he : a*b=1 := coprime_one (by decide : Nat.Coprime 5 7) ht (by rw [mul_pow,h])
  apply hn
  apply (echo_iff hu hv).mpr
  exact Or.inr (mul_left_cancel₀ (unit_ne hv) (by rw [mul_comm b a,he,unit_conj hv]))

theorem five_contradiction (hu : ∀ x∈M,‖x‖=1)
    (h : ∀ y, traceProd M y=(triple y)^2-y-2)
    (he : e∈M) (hf : f∈M) (hne : e≠f) (hp : M.prod=(e*f)^2) : False := by
  obtain ⟨a,b,N,rfl,ha,hb,ht,hn⟩ := five_seven hu h
  obtain ⟨h₁,h₂⟩ := five_separate ha hb ht
  have h₃ := pow_ne_zero 7 (unit_ne (root_unit (by decide) ha))
  have h₄ := pow_ne_zero 7 (unit_ne (root_unit (by decide) hb))
  have h₅ := mul_ne_zero h₃ h₄
  have hg : a^7*b^7=(e^7*f^7)^2 := by
    have hq := congrArg (fun x : ℂ => x^7) hp
    simp only [Multiset.prod_cons,mul_pow,seven_prod hn,mul_one] at hq
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm (7:ℕ)]
    rw [←pow_mul,←pow_mul] at hq
    exact hq
  have hx : a^7*b^7≠(a^7*b^7)^2 := by
    intro h'
    apply h₂
    apply mul_left_cancel₀ h₅
    rw [←sq,mul_one]
    exact h'.symm
  have hw (x : ℂ) (h : x∈a ::ₘ b ::ₘ N) : x=a ∨ x=b ∨ x^7=1 := by
    simp only [Multiset.mem_cons] at h
    exact h.imp_right (Or.imp_right (hn _))
  rcases hw e he with h'|h'|h' <;> rcases hw f hf with h''|h''|h''
  · exact hne (h'.trans h''.symm)
  · exact hx (by rwa [h',h''] at hg)
  · rw [h',h'',mul_one,sq (a^7)] at hg
    exact h₁ (mul_left_cancel₀ h₃ hg).symm
  · exact hx (by rwa [h',h'',mul_comm (b^7)] at hg)
  · exact hne (h'.trans h''.symm)
  · rw [h',h'',mul_one,sq (b^7)] at hg
    exact h₁ (mul_right_cancel₀ h₄ hg)
  · rw [h',h'',one_mul,sq (a^7)] at hg
    exact h₁ (mul_left_cancel₀ h₃ hg).symm
  · rw [h',h'',one_mul,sq (b^7)] at hg
    exact h₁ (mul_right_cancel₀ h₄ hg)
  rw [h',h'',one_mul,one_pow] at hg
  exact h₂ hg

end Panel
end Fu

end Directions.BandGap.Lift
