/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichCluster

/-!
# A large family of homotheties with bounded scales
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion Quotients Dilations

variable {G : Finset Motion} {s₀ : ℂ → ℝ} {E : Finset (ℂ × ℂ)}

theorem target_slice (K : ℕ) (hk : 0 < K) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P U : Finset ℂ} {B : ℕ} {G : Finset Motion},
      LineBound P B → 0 < P.card → P.card ≤ K*G.card → U.card ≤ K*P.card →
      (∀ g ∈ G, P.card ≤ K*(domain P U g).card) →
      fewScales G P.card C ∨ P.card ≤ C*B := by
  let t := 2*(K^2*K)
  have ht : 0 < t := by unfold t;positivity
  let d := t+290*t^3*K
  have hd : 0 < d := by unfold d;positivity
  let l := K+K*(4*d)+4096*d^10
  have hl : 0 < l := by unfold l;positivity
  have hkl : K ≤ l := by unfold l;omega
  obtain ⟨c,hc,h⟩ := tight_target l hl
  refine ⟨6*t+c,by positivity,?_⟩
  intro P U B G hb hn hm hu hh
  by_cases he : 6*t ≤ P.card
  · have h₁ := mass hn hu hh
    change G.card^2 ≤ t*∑ x ∈ G, (nbr G (family P G t) x).card at h₁
    have h₂ := (family_bound P G ht he).trans (Nat.mul_le_mul_left _ hm)
    rw [←mul_assoc] at h₂
    obtain ⟨A,ha,hA,hq⟩ := extract (Nat.pos_of_mul_pos_left (hn.trans_le hm))
      (h₁.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      (h₂.trans (Nat.mul_le_mul_right G.card (Nat.le_add_left _ _)))
    have hr : P.card ≤ K*(4*d)*A.card :=
      (hm.trans (Nat.mul_le_mul_left _ hA)).trans_eq (mul_assoc ..).symm
    rcases h hb hn (hr.trans (Nat.mul_le_mul_right _ (show K*(4*d) ≤ l by unfold l;omega)))
      (hu.trans (Nat.mul_le_mul_right _ hkl)) (fun g hg => (hh g (ha hg)).trans
      (Nat.mul_le_mul_right _ hkl))
      (hq.trans (Nat.mul_le_mul_right _ (show 4096*d^10 ≤ l by unfold l;omega))) with h'|h'
    · exact Or.inl (h'.weaken (K:=1) ha (by simp) (by omega) (by omega))
    exact Or.inr (h'.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
  right
  exact (le_of_not_ge he).trans ((Nat.le_add_right ..).trans
    (Nat.le_mul_of_pos_right _ (line_positive (card_pos.mp hn) hb)))

def anchors (X P U : Finset ℂ) (s : ℂ → ℝ) (K : ℕ) :=
  X.filter fun x => P.card ≤ 2*K^2*(domain P U (fromView s x)).card

theorem anchors_card (hn : 0 < P.card) (hx : X.card ≤ K*P.card)
    (hv : Valid s₀ X) (he : E ⊆ X ×ˢ P) (hu : E.image (view s₀) ⊆ U)
    (hm : P.card^2 ≤ K*E.card) :
    P.card ≤ 2*K*(anchors X P U s₀ K).card := by
  let Y := anchors X P U s₀ K
  let F := fun x => (domain P U (fromView s₀ x)).card
  have hh (e : ℂ × ℂ) (h : e ∈ E) : e.1 ∈ X := (mem_product.mp (he h)).1
  have hd : E.card ≤ ∑ x ∈ X, F x := by
    conv_lhs => rw [←freq_sum hh]
    apply sum_le_sum
    intro x h
    apply card_le_card_of_injOn (view s₀)
    · rintro ⟨u,v⟩ h'
      obtain ⟨h',hx'⟩ := mem_filter.mp h'
      change u=x at hx'
      subst u
      exact mem_filter.mpr ⟨hu (mem_image_of_mem _ h'),by
        rw [map_back hv h];exact (mem_product.mp (he h')).2⟩
    rintro ⟨u,v⟩ h' ⟨w,z⟩ h'' hh'
    have e₁ : u=x := (mem_filter.mp h').2
    have e₂ : w=x := (mem_filter.mp h'').2
    subst u w
    exact Prod.ext rfl ((map_back hv h v).symm.trans
      ((congrArg (fromView s₀ x).act hh').trans (map_back hv h z)))
  have hs (x) (hx : x ∈ X) : 2*K^2*F x ≤ P.card+P.card*(2*K^2)*(if x ∈ Y then 1 else 0) := by
    split
    · have he' : F x ≤ P.card := card_le_card_of_injOn (fromView s₀ x).act
        (fun _ h => (mem_filter.mp h).2) (fromView s₀ x).injective.injOn
      rw [mul_one,mul_comm P.card]
      exact (Nat.mul_le_mul_left _ he').trans (Nat.le_add_left ..)
    next ht =>
      exact (le_of_not_ge (fun h => ht (mem_filter.mpr ⟨hx,h⟩))).trans (Nat.le_add_right ..)
  have hb := sum_le_sum hs
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←card_as_sum] at hb
  have hy : X.filter (· ∈ Y) = Y := filter_mem_eq_inter .. |>.trans
    (inter_eq_right.mpr (filter_subset ..))
  rw [hy] at hb
  have hp := Nat.pos_of_mul_pos_right ((pow_pos hn 2).trans_le hm)
  apply Nat.le_of_mul_le_mul_left _ (show 0<K*P.card by positivity)
  change K*P.card*P.card ≤ K*P.card*(2*K*Y.card)
  linarith only [Nat.mul_le_mul_left (2*K) hm,Nat.mul_le_mul_left (2*K^2) hd,
    hb,Nat.mul_le_mul_right P.card hx]

end Directions.BandGap.Lift.Rich
