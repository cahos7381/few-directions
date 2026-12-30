/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketDifference

/-!
# A bounded scale dictionary preserves many actual edges
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open Motion Quotients Dilations

variable {P X U : Finset ℂ} {K : ℕ} {s₀ : ℂ → ℝ} {E : Finset (ℂ × ℂ)}

theorem source_slice (K L : ℕ) (hk : 0 < K) (hu : 0 < L) :
    ∃ C : ℕ, 0 < C ∧ ∀ {X P U : Finset ℂ} {B : ℕ} {G : Finset Motion},
      LineBound X B → Set.InjOn offset ↑G → G.image offset ⊆ X →
      P.card ≤ K*G.card → U.card ≤ L*P.card →
      (∀ g ∈ G, P.card ≤ K*(domain P U g).card) →
      fewScales G P.card C ∨ P.card ≤ C*B := by
  let t := 2*(K^2*L)
  have ht : 0 < t := by unfold t;positivity
  let d := t+290*t^3*K
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨c,hc,h⟩ := coarsen d hd
  refine ⟨6*t+c+K*c,by positivity,?_⟩
  intro X P U B G hl hi hp hn hv hh
  rcases Nat.eq_zero_or_pos P.card with hz|hz
  · exact Or.inr (hz.le.trans (Nat.zero_le _))
  by_cases he : 6*t ≤ P.card
  · have hm := mass hz hv hh
    change G.card^2 ≤ t*∑ x ∈ G, (nbr G (family P G t) x).card at hm
    have hu' := (family_bound P G ht he).trans (Nat.mul_le_mul_left _ hn)
    rw [←mul_assoc] at hu'
    rcases h hl hi hp (Nat.pos_of_mul_pos_left (hz.trans_le hn))
      (hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      (hu'.trans (Nat.mul_le_mul_right G.card (Nat.le_add_left _ _))) with h'|h'
    · exact Or.inl (h'.weaken (Subset.refl _) hn (by omega) (by omega))
    right
    linarith only [hn,Nat.mul_le_mul_left K h',Nat.zero_le ((6*t+c)*B)]
  right
  have hx : X.Nonempty := ((card_pos.mp (Nat.pos_of_mul_pos_left
    (hz.trans_le hn))).image offset).mono hp
  exact (le_of_not_ge he).trans ((show 6*t ≤ 6*t+c+K*c by omega).trans
    (Nat.le_mul_of_pos_right _ (line_positive hx hl)))

theorem either_slice (K : ℕ) (hk : 0 < K) :
    ∃ C : ℕ, 0 < C ∧ ∀ {X P U : Finset ℂ} {B : ℕ} {G : Finset Motion},
      (LineBound X B ∨ LineBound P B) → Set.InjOn offset ↑G → G.image offset ⊆ X →
      0 < P.card → P.card ≤ K*G.card → U.card ≤ K*P.card →
      (∀ g ∈ G, P.card ≤ K*(domain P U g).card) →
      fewScales G P.card C ∨ P.card ≤ C*B := by
  obtain ⟨c,hc,h⟩ := source_slice K K hk hk
  obtain ⟨d,hd,h'⟩ := target_slice K hk
  refine ⟨c+d,by positivity,?_⟩
  intro X P U B G hl hi hs hn hm hu hh
  rcases hl with hl|hl
  · rcases h hl hi hs hm hu hh with he|he
    · exact Or.inl (he.weaken (K:=1) (Subset.refl _) (by simp) (by omega) (by omega))
    exact Or.inr (he.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
  rcases h' hl hn hm hu hh with he|he
  · exact Or.inl (he.weaken (K:=1) (Subset.refl _) (by simp) (by omega) (by omega))
  exact Or.inr (he.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))

theorem freq_domain (hv : Valid s₀ X) (he : E ⊆ X ×ˢ P)
    (hu : E.image (view s₀) ⊆ U) {x : ℂ} (h : x ∈ X) :
    freq E Prod.fst x ≤ (domain P U (fromView s₀ x)).card := by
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

def richRows (X P : Finset ℂ) (E : Finset (ℂ × ℂ)) (K : ℕ) :=
  X.filter fun x => P.card ≤ 2*K^2*freq E Prod.fst x

theorem richRows_card (hn : 0 < P.card) (hx : X.card ≤ K*P.card)
    (he : E ⊆ X ×ˢ P)
    (hm : P.card^2 ≤ K*E.card) :
    P.card ≤ 2*K*(richRows X P E K).card := by
  let Y := richRows X P E K
  let F := fun x => freq E Prod.fst x
  have hh (e : ℂ × ℂ) (h : e ∈ E) : e.1 ∈ X := (mem_product.mp (he h)).1
  have hd : E.card ≤ ∑ x ∈ X, F x := by
    conv_lhs => rw [←freq_sum hh]
  have hs (x) (hx : x ∈ X) : 2*K^2*F x ≤ P.card+P.card*(2*K^2)*(if x ∈ Y then 1 else 0) := by
    split
    · have he' : F x ≤ P.card := by
        apply card_le_card_of_injOn Prod.snd
        · exact fun _ h => (mem_product.mp (he (mem_filter.mp h).1)).2
        intro a ha b hb hh
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hh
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
