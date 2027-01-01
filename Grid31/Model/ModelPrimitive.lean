/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Model.ModelKernel

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Model

variable {T : Points}

theorem divide {v : Vec ℤ} {p : ℕ} (hp : p.Prime)
    (hd : ∀ j, (p:ℤ) ∣ v j) {H : ℕ} (hn : v ≠ 0) (hb : ∀ j, (v j).natAbs ≤ H)
    (hc : Lies (form v) T) :
    ∃ u : Vec ℤ, u ≠ 0 ∧ (∀ j, (u j).natAbs ≤ H / p) ∧ Lies (form u) T := by
  let u : Vec ℤ := fun j => v j / (p:ℤ)
  have eq (j) : (p:ℤ) * u j = v j := Int.mul_ediv_cancel' (hd j)
  refine ⟨u,?_,?_,?_⟩
  · intro e
    apply hn
    funext j
    rw [← eq,e,Pi.zero_apply,mul_zero]
  · intro j
    rw [Nat.le_div_iff_mul_le hp.pos,mul_comm,← Int.natAbs_natCast p,← Int.natAbs_mul,eq]
    exact hb j
  intro z hz
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [mul_zero,← hc z hz]
  dsimp only [Form.val,form]
  rw [← eq 0,← eq 1,← eq 2,← eq 3,← eq 4,← eq 5]
  ring

theorem prim (H : ℕ) (v : Vec ℤ) (hn : v ≠ 0) (hb : ∀ j, (v j).natAbs ≤ H)
    (hc : Lies (form v) T) :
    ∃ u : Vec ℤ, u ≠ 0 ∧ (form u).bounded H ∧ (form u).primitive ∧ Lies (form u) T := by
  induction H using Nat.strong_induction_on generalizing v with
  | ind H ih =>
    by_cases h : (form v).primitive
    · exact ⟨v,hn,⟨hb 0,hb 1,hb 2,hb 3,hb 4,hb 5⟩,h,hc⟩
    unfold Form.primitive at h
    push Not at h
    obtain ⟨p,hp,h0,h1,h2,h3,h4,h5,_⟩ := h
    have hd : ∀ j, (p:ℤ) ∣ v j := by
      intro j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    have hpos : 0 < H := by
      by_contra! hl
      apply hn
      funext j
      have h := hb j
      simp only [Pi.zero_apply]
      omega
    have hlt := Nat.div_lt_self hpos hp.one_lt
    obtain ⟨u,hnu,hbu,hcu⟩ := divide hp hd hn hb hc
    obtain ⟨w,hw,⟨a,b,c,d,e,f⟩,hw',hw''⟩ := ih _ hlt u hnu hbu hcu
    exact ⟨w,hw,⟨a.trans hlt.le,b.trans hlt.le,c.trans hlt.le,d.trans hlt.le,
      e.trans hlt.le,f.trans hlt.le⟩,hw',hw''⟩

end Model

end Directions.Grid
