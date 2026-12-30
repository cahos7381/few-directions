/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleWarp

/-!
# A fixed amount of charge per pair of observed endpoints
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)} {g : Test}

def fiber (g : Test) (P : Finset ℂ) (S T C K q : ℕ) (f : ℂ × ℂ) :=
  P.offDiag.filter fun e => Short P K e ∧ e.1 = f.1 ∧
    length P f e.2*T ≤ q*eyes g P S C f

theorem fiber_size (hc : Rank.Projection.Clean P) (hs : 0 < T) (g : Test) (C K q : ℕ)
    (f : ℂ × ℂ) :
    (fiber g P S T C K q f).card*T ≤ 2*K*q*eyes g P S C f := by
  let d := tick P f.1 f.2
  let R := q*eyes g P S C f/T
  let J := Ico (d-R) (d+R)
  have hJ : J.card ≤ 2*R := by
    unfold J
    rw [Nat.card_Ico]
    omega
  let U := fiber g P S T C K q f
  have he (e) (h : e ∈ U) : Short P K e := (mem_filter.mp h).2.1
  have hz (e) (h : e ∈ U) : blockKey P 0 e ∈ ({(f.1,0)} : Finset (ℂ × ℕ)) := by
    have h₁ := (mem_filter.mp h).2.2.1
    simp [blockKey,h₁]
  have hj (e) (h : e ∈ U) : tick P e.1 e.2%0 ∈ J := by
    obtain ⟨_,_,hf,ht⟩ := mem_filter.mp h
    have hh : length P f e.2 ≤ R := (Nat.le_div_iff_mul_le hs).mpr ht
    rw [Nat.mod_zero,hf]
    dsimp [length] at hh
    unfold J d
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have h := charge hc he hz hj
  rw [card_singleton,one_mul] at h
  calc
    _ ≤ K*(2*R)*T := Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ hJ))
    _ = 2*K*(R*T) := by ring
    _ ≤ 2*K*(q*eyes g P S C f) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ = _ := by ring

theorem Pass.charge {J : ℕ} (h : Pass g P S T E) (hc : Rank.Projection.Clean P)
    (hd : (lines P).card ≤ D*P.card) (hs : 0 < S) (hs' : S ≤ P.card) (hj : S ≤ J*T)
    (he : ∀ e ∈ E, Short P K e) (hl : ∀ e ∈ E, ¬Crowded P S C e.swap)
    (hk : Test.Bound g P S C (J*(2*K*q*a*(D+1)))) :
    a*E.card ≤ a*(rare E P q).card + P.card^2 := by
  let Y := (P ×ˢ P).biUnion (fiber g P S T C K q)
  have hu : E ⊆ rare E P q ∪ Y := by
    intro e hh
    by_cases hn : e ∈ rare E P q
    · exact mem_union_left _ hn
    obtain ⟨u,hu,ht⟩ := h.many he hl hh hn
    have hw := he _ hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨(e.1,u),
      mem_product.mpr ⟨(mem_offDiag.mp hw.1).1,hu⟩,mem_filter.mpr ⟨hw.1,hw,rfl,ht⟩⟩)
  have hy : Y.card*T ≤ 2*K*q * ∑ f ∈ P ×ˢ P, eyes g P S C f := by
    apply (Nat.mul_le_mul_right T card_biUnion_le).trans
    rw [sum_mul,mul_sum]
    have ht : 0 < T := Nat.pos_of_mul_pos_left (hs.trans_le hj)
    exact sum_le_sum fun f _ => fiber_size hc ht g C K q f
  have hY : a*Y.card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D+1 by omega)
    apply Nat.le_of_mul_le_mul_right _ hs
    calc
      _ ≤ (D+1)*(a*Y.card)*(J*T) := Nat.mul_le_mul_left _ hj
      _ = J*(D+1)*a*(Y.card*T) := by ring
      _ ≤ J*(D+1)*a*(2*K*q * ∑ f ∈ P ×ˢ P, eyes g P S C f) := Nat.mul_le_mul_left _ hy
      _ = (J*(2*K*q*a*(D+1))) * ∑ f ∈ P ×ˢ P, eyes g P S C f := by ring
      _ ≤ _ := hk.eyes hd hs'
  have h₁ := Nat.mul_le_mul_left a ((card_le_card hu).trans (card_union_le ..))
  rw [mul_add] at h₁
  exact h₁.trans (Nat.add_le_add_left hY _)

end Directions.BandGap.Lift.Angles
