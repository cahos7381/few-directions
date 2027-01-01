/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoClump

/-!
# Contradiction inside one dense observation cell
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Shelves

structure Guard (P X : Finset ℂ) (K C B J m l W A M k T L b : ℕ) (e : ℂ × ℂ) : Prop where
  dim : e.swap ∉ lit P J m
  remote : e ∉ packets P l l (B-1)
  line : ¬onLine P X B A (charge K C M) k e
  ratio : ¬catches P X B (width C*T+L) (charge K C T) b W e

theorem Scope.blocked (h : Scope P G i r (width C*T) L b)
    (hb : Block P X Y E F K) (hs : G ⊆ F)
    (ha : ∀ e ∈ G, Calm P K C T e ∧ Calm P K C (M*k) e)
    (hd : ∀ e ∈ G, ∀ f ∈ G, lane P T e=lane P T f)
    (hZ : Z ⊆ G) (hn : T^2 ≤ q*Z.card)
    (hguard : ∀ e ∈ Z, Guard P X K C B J m l W A M k T L b e ∧ Stock P G R A M k e K)
    (hw : Dictionary (Z.image Prod.swap) H T)
    (hv : Inverse (2*width C+1) q H I J W m T)
    (hi : 0 < I) (hr : 4*I*(2*width C+1) ≤ R) (ht : 4*I*k ≤ T)
    (hB : 0 < B) (hl : 2*(width C*T)+L ≤ l) (hk : 6 ≤ k) (hk' : k^2 ≤ b)
    (hA : 0 < A*k) (hm : 0 < M*k) : False := by
  have hk₀ : 0 < k := by omega
  have ht₀ := (show 0 < 4*I*k by positivity).trans_le ht
  obtain ⟨U,hU,hu,hx,hy⟩ := h.domain ht₀
  have hsx : Z.image Prod.fst ⊆ G.image Prod.fst := image_mono _ hZ
  have hsy : Z.image Prod.snd ⊆ G.image Prod.snd := image_mono _ hZ
  have h₁ : LineBound (Z.image Prod.fst) (T/(2*I)) := by
    by_contra hh
    obtain ⟨V,hv,hv',hc,hd⟩ := clump (Nat.succ_pos _) hi hk₀ hr ht hU (hsx.trans hx) hh
    obtain ⟨x,h₀⟩ := card_pos.mp ((Nat.succ_pos k).trans_le hv')
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hv h₀)
    obtain ⟨hh,hs'⟩ := hguard _ he
    exact hh.line (h.line hb hs hm (fun _ h => (ha _ h).2) (hZ he) hB hl hh.remote
      (hv.trans hsx) hv' hc h₀ (fun _ h => hd _ h _ h₀) hs' hA hk hk')
  have h₂ : Disjoint (Z.image Prod.swap) (lit P J m) := by
    apply disjoint_left.mpr
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact (hguard _ hf).1.dim
  have h₃ : Z.image Prod.swap ⊆ Z.image Prod.snd ×ˢ Z.image Prod.fst := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨mem_image_of_mem _ hf,mem_image_of_mem _ hf⟩
  have h₄ : T^2 ≤ q*(Z.image Prod.swap).card := by
    rwa [card_image_of_injective _ Prod.swap_injective]
  obtain ⟨V,hv,hv',hc,x,h₀,w,h₅,hne,α,hα,h₆⟩ :=
    hv h.regular hU hu (hsx.trans hx) (hsy.trans hy) h₃ h₄ h₂ hw h₁
  obtain ⟨e,he,rfl⟩ := mem_image.mp (hv h₀)
  have hh := (hguard _ he).1
  exact hh.ratio (h.ratio hb hs ht₀ (fun _ h => (ha _ h).1) hd (hZ he) hB hl hh.remote
    (hv.trans hsx) hv' hc h₀ h₅ hne hα (targets_subset hb hs (hsx h₆)))

def sampleSize (D d : ℕ) := 2*(D+1)*d

def screenCost (D d C : ℕ) := 2*sampleSize D d*width C^2

theorem no_dense (hc : Rank.Projection.Clean P) (hb : Block P X Y E F K)
    (hn : (lines P).card ≤ D*P.card) (hs : G ⊆ F)
    (ha : ∀ e ∈ G, Calm P K C T e ∧ Calm P K C (M*k) e)
    (hz : Z ⊆ G) (hZ : Dense P d Z)
    (hguard : ∀ e ∈ Z, Guard P X K C B J m l W A M k T L b e ∧ Stock P G R A M k e K)
    (hw : Windows P F (width C*T) (screenCost D d C) H L b)
    (hv : Inverse (2*width C+1) (2*sampleSize D d) (H*width C) I J W m T)
    (hi : 0 < I) (hr : 4*I*(2*width C+1) ≤ R) (ht : 4*I*k ≤ T)
    (hB : 0 < B) (hl : 2*(width C*T)+L ≤ l) (hk : 6 ≤ k) (hk' : k^2 ≤ b)
    (hA : 0 < A*k) (hm : 0 < M*k) (hT : T ≤ P.card) (h₁ : A ∣ M) (h₂ : M*k ∣ T) :
    False := by
  have hk₀ : 0 < k := by omega
  have ht₀ := (show 0 < 4*I*k by positivity).trans_le ht
  obtain ⟨a₀,h₀⟩ := hZ.cell hc (fun _ h => hb.short _ (hs (hz h))) hn hT ht₀
  have hp : 0 < (cell P Z T a₀).card := Nat.pos_of_mul_pos_left ((pow_pos ht₀ _).trans_le h₀)
  obtain ⟨e,he⟩ := card_pos.mp hp
  have he' := cell_subset hz he
  have hw' := hw e (hs (mem_filter.mp he').1)
  obtain ⟨r,h₃,h₄⟩ := cell_scope hc hb hs (fun _ h => (ha _ h).1) ht₀ he' hw'
  obtain ⟨V,hV,h₅,h₆⟩ := h₃.screen h₄ (cell_subset hz) h₀
  apply h₃.blocked hb ((filter_subset _ _).trans hs) (fun _ h => ha _ (mem_filter.mp h).1)
    (fun _ h _ h' => cell_equal h h') (hV.trans (cell_subset hz)) h₅ _ h₆ hv hi hr ht
    hB hl hk hk' hA hm
  intro f hf
  obtain ⟨hh,ht⟩ := hguard _ (mem_filter.mp (hV hf)).1
  exact ⟨hh,ht.cell h₁ h₂ (cell_subset hz (hV hf))⟩

end Directions.BandGap.Lift.TwoObserver
