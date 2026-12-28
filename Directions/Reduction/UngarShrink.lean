module

public import Directions.Reduction.UngarMirror

/-!
# A block of reversed labels can erode by only one at either end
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

theorem Move.passed (hm : Move P f g j) (hp : sep P) (hx : x∈P) (hz : z∈P)
    (hxz : f x < f z) (hgz : f z ≤ g x) : Edge P j x z := by
  by_contra he
  have hsub : (P.filter fun y => g y < g x) ⊂ (P.filter fun y => f y < f z) := by
    constructor
    · intro y hy
      obtain ⟨hy,hgy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hy,?_⟩
      by_contra! hzy
      rcases eq_or_ne z y with rfl|hne
      · exact he (hm.rev hx hy hxz hgy)
      exact he (hm.inside hp hx hy hz hxz
        (hzy.lt_of_ne fun h => hne (hm.src.inj hz hy h)) hgy)
    intro h
    exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hx,hxz⟩))).2
  have hc := card_lt_card hsub
  rw [hm.dst.init hx,hm.src.init hz] at hc
  omega

theorem Band.lower_bound (hb : Band P h f i (k+1)) (hm : Move P f g j) (hp : sep P)
    (hh : P.card = 2*h) (hne : i ≠ j) (hx : x∈P) (hs : near h k (g x)) :
    h ≤ f x+(k+1) := by
  have ht := hb.le
  unfold near at hs
  by_contra! he
  obtain ⟨y,hy,hy'⟩ := hm.src.get (show h-(k+1)<P.card by omega)
  obtain ⟨z,hz,hz'⟩ := hm.src.get (show h-k<P.card by omega)
  have hn : y ≠ z := ne_of_apply_ne f (by omega)
  have h₁ := hm.passed hp hx hy (by omega) (by omega)
  have h₂ := hm.passed hp hx hz (by omega) (by omega)
  exact hne ((hb.edge hy hz hn (by unfold near;omega) (by unfold near;omega)).index
    (hp.join h₁ h₂ hn))

theorem Band.shrink (hb : Band P h f i (k+1)) (hm : Move P f g j) (hp : sep P)
    (hh : P.card = 2*h) (hne : i ≠ j) : Band P h g i k := by
  have aux (x : ℂ) (hx : x∈P) (hs : near h k (g x)) : near h (k+1) (f x) := by
    have hv := (hb.flip hm.src hh).lower_bound hm.flip hp hh hne hx
      ((hm.dst.flip_near hx hh).mpr hs)
    have := hm.src.bound x hx
    unfold mirror at hv
    exact ⟨hb.lower_bound hm hp hh hne hx hs,by omega⟩
  exact ⟨Nat.le_of_succ_le hb.le,fun hx hy hn hs hs' =>
    hb.edge hx hy hn (aux _ hx hs) (aux _ hy hs')⟩

theorem Band.unique (hb : Band P h f i (k+1)) (hb' : Band P h f j (l+1))
    (hf : Board P f) (hh : P.card = 2*h) : i=j := by
  have hk := hb.le
  obtain ⟨x,hx,hx'⟩ := hf.get (show h-1<P.card by omega)
  obtain ⟨y,hy,hy'⟩ := hf.get (show h<P.card by omega)
  have hn : x ≠ y := ne_of_apply_ne f (by omega)
  exact (hb.edge hx hy hn (by unfold near;omega) (by unfold near;omega)).index
    (hb'.edge hx hy hn (by unfold near;omega) (by unfold near;omega))

end Ungar

end Directions
