module

public import Directions.Reduction.UngarMiddle

/-!
# Crossing blocks around the median
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ungar

open scoped Classical
open Wiring Grid
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d : ℝ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

def near (h k n : ℕ) := h ≤ n+k ∧ n < h+k

structure Band (P : Finset ℂ) (h : ℕ) (f : ℂ → ℕ) (i k : ℕ) : Prop where
  le : k ≤ h
  edge : ∀ {x y}, x∈P → y∈P → x ≠ y → near h k (f x) → near h k (f y) → Edge P i x y

theorem Move.join_interval (hm : Move P f g i) (hp : sep P)
    (hx : x∈P) (hy : y∈P) (hf : f x < f y) (hg : g y < g x)
    (hz : z∈P) (hne : x ≠ z) (hl : f x ≤ f z) (hr : f z ≤ f y) : Edge P i x z := by
  rcases eq_or_ne z y with rfl|hne'
  · exact hm.rev hx hy hf hg
  exact hm.inside hp hx hy hz (hl.lt_of_ne (fun he => hne (hm.src.inj hx hz he)))
    (hr.lt_of_ne (fun he => hne' (hm.src.inj hz hy he))) hg

theorem Move.large (hm : Move P f g i) (hp : sep P) (hh : P.card = 2*h)
    (hk : k ≤ (up P h f g).card) : Band P h f i k := by
  have hle : k ≤ h := hk.trans ((card_le_card (sdiff_subset ..)).trans
    (hm.src.bottom (by omega : h ≤ P.card)).le)
  refine ⟨hle,fun {a b} ha hb hab ha' hb' => ?_⟩
  unfold near at ha' hb'
  have hk' : 0 < k := by omega
  obtain ⟨x,hx,h₁⟩ := hm.src.witness hh hk hk'
  rw [hm.src.up_eq hm.dst (by omega)] at hk
  obtain ⟨y,hy,h₂⟩ := hm.src.witness' hh hk hk' hle
  obtain ⟨hx',h₃,h₄⟩ := up_iff.mp hx
  obtain ⟨hy',h₅,h₆⟩ := up_iff.mp hy
  have he {z : ℂ} := hm.join_interval (z:=z) hp hx' hy' (h₃.trans_le h₆) (h₅.trans_le h₄)
  rcases eq_or_ne x a with rfl|hxa
  · exact he hb hab (by omega) (by omega)
  rcases eq_or_ne x b with rfl|hxb
  · exact (he ha hxa (by omega) (by omega)).flip
  exact hp.join (he ha hxa (by omega) (by omega)) (he hb hxb (by omega) (by omega)) hab

theorem Move.large' (hm : Move P f g i) (hp : sep P) (hh : P.card = 2*h)
    (hk : k ≤ (up P h f g).card) : Band P h g i k :=
  hm.swap.large hp hh (by rwa [← hm.src.up_eq hm.dst (by omega)])

end Ungar

end Directions
