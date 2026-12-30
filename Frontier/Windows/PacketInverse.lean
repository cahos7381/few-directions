/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketSlice

/-!
# Inverting a dense family of actual observations
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open Motion Dilations

variable {P X U : Finset ℂ} {C K : ℕ} {s₀ : ℂ → ℝ} {E : Finset (ℂ × ℂ)}

def fee (K C : ℕ) := C + C*K + 2*K^2

theorem scaled_parallel (hn : 0 < P.card) (hv : Valid s₀ X) (he : E ⊆ X ×ˢ P)
    (hg : fewScales ((richRows X P E K).image (fromView s₀)) P.card C)
    (hu : (E.image (view s₀)).card ≤ K*P.card) :
    ∃ d, ∃ A ⊆ parallel E d, P.card ≤ fee K C ^ 3 * A.card ∧
      A.card^3 ≤ (fee K C ^ 4)^4 * fee K C ^ 2 * additive A := by
  obtain ⟨F,hf,hc,ht⟩ := hg
  let Y := F.image offset
  have hm : Y ⊆ richRows X P E K := by
    apply image_subset_iff.mpr
    intro g h
    obtain ⟨x,hx',rfl⟩ := mem_image.mp (hf h)
    rwa [fromView,move_offset]
  have hs : Y ⊆ X := hm.trans (filter_subset ..)
  have hi : Set.InjOn offset ↑F := by
    intro g hg h hh he
    obtain ⟨x,_,rfl⟩ := mem_image.mp (hf hg)
    obtain ⟨y,_,rfl⟩ := mem_image.mp (hf hh)
    rw [fromView,fromView,move_offset,move_offset] at he
    rw [he]
  have hl : Y.image s₀ ⊆ F.image scale := by
    apply image_subset_iff.mpr
    intro x hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨g,hg,?_⟩
    obtain ⟨x,hx',rfl⟩ := mem_image.mp (hf hg)
    rw [fromView,move_offset,move_scale (hv _ (mem_filter.mp hx').1)]
  rw [←card_image_of_injOn hi] at hc
  have hd : ((starts E Y).image difference).card ≤ fee K C * P.card := by
    let U := E.image (view s₀)
    have hd' := dictionary (s₀:=s₀) (X:=Y) (fun _ h => hv _ (hs h)) P U
    have hh : starts E Y ⊆ (Y ×ˢ P).filter fun e => view s₀ e ∈ U :=
      fun _ h => mem_filter.mpr ⟨starts_sub he h,mem_image_of_mem _ (mem_filter.mp h).1⟩
    apply ((card_le_card (image_mono difference hh)).trans hd').trans
    exact (Nat.mul_le_mul ((card_le_card hl).trans ht) hu).trans (by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold fee;omega))
  have hr (x : ℂ) (hx : x ∈ Y) : P.card ≤ fee K C * freq (starts E Y) Prod.fst x := by
    have hh : freq (starts E Y) Prod.fst x = freq E Prod.fst x := by
      unfold freq starts
      congr 1
      ext e
      simp only [mem_filter]
      aesop
    rw [hh]
    exact (mem_filter.mp (hm hx)).2.trans (Nat.mul_le_mul_right _ (by unfold fee;omega))
  obtain ⟨d,h₁,h₂⟩ := parallel_rich (starts_sub he) hd
    (hc.trans (Nat.mul_le_mul_right _ (by unfold fee;omega))) hr hn
  exact ⟨d,_,image_mono _ (filter_subset_filter _ (filter_subset ..)),h₁,h₂⟩

theorem packet_inverse (K : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ {P X : Finset ℂ} {B : ℕ} {s : ℂ → ℝ} {E : Finset (ℂ × ℂ)},
      (LineBound X B ∨ LineBound P B) → X.card ≤ K*P.card → Valid s X → E ⊆ X ×ˢ P →
      P.card^2 ≤ K*E.card → (E.image (view s)).card ≤ K*P.card →
      P.card ≤ H*B ∨
        ∃ d, ∃ A ⊆ parallel E d, P.card ≤ H*A.card ∧ A.card^3 ≤ H*additive A := by
  let t := 2*K+K+2*K^2+1
  have ht : 0 < t := Nat.succ_pos _
  obtain ⟨c,hc,h⟩ := either_slice t ht
  refine ⟨c + fee K c ^ 3 + (fee K c ^ 4)^4 * fee K c ^ 2,by positivity,?_⟩
  intro P X B s E hb hx hv he hm hu
  rcases Nat.eq_zero_or_pos P.card with hn|hn
  · exact Or.inl (hn.le.trans (Nat.zero_le _))
  let U := E.image (view s)
  let G := (richRows X P E K).image (fromView s)
  have h₁ : P.card ≤ t*G.card := by
    unfold G
    rw [card_image_of_injective _ (fromView_injective s)]
    exact (richRows_card hn hx he hm).trans (Nat.mul_le_mul_right _ (by unfold t;omega))
  have h₂ : U.card ≤ t*P.card := hu.trans (Nat.mul_le_mul_right P.card (by unfold t;omega))
  have h₃ (g) (hg : g ∈ G) : P.card ≤ t*(domain P U g).card := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hg
    obtain ⟨hx',h'⟩ := mem_filter.mp hx'
    exact h'.trans (Nat.mul_le_mul (by unfold t;omega) (freq_domain hv he (Subset.refl _) hx'))
  have hi : Set.InjOn offset ↑G := by
    intro g hg h hh h'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    obtain ⟨y,_,rfl⟩ := mem_image.mp hh
    rw [fromView,fromView,move_offset,move_offset] at h'
    rw [h']
  have hp : G.image offset ⊆ X := by
    apply image_subset_iff.mpr
    intro g hg
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hg
    rw [fromView,move_offset]
    exact (mem_filter.mp hx').1
  rcases h hb hi hp hn h₁ h₂ h₃ with hs | hs
  · obtain ⟨d,A,ha,hh,hq⟩ := scaled_parallel hn hv he hs hu
    exact Or.inr ⟨d,A,ha,hh.trans (Nat.mul_le_mul_right _ (by omega)),
      hq.trans (Nat.mul_le_mul_right _ (by omega))⟩
  exact Or.inl (hs.trans (Nat.mul_le_mul_right _ (by omega)))

end Directions.BandGap.Lift.Rich
