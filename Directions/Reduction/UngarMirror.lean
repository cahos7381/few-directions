module

public import Directions.Reduction.UngarBand

/-!
# Reflection of projection boards at the cut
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

def mirror (P : Finset ℂ) (f : ℂ → ℕ) (x : ℂ) := P.card-1-f x

theorem Board.flip (hf : Board P f) : Board P (mirror P f) := by
  constructor
  · intro x hx
    have := hf.bound x hx
    unfold mirror
    omega
  intro x hx y hy he
  have h₁ := hf.bound x hx
  have h₂ := hf.bound y hy
  apply hf.inj hx hy
  unfold mirror at he
  omega

theorem Board.flip_lt (hf : Board P f) (hx : x∈P) (hy : y∈P) :
    mirror P f x < mirror P f y ↔ f y < f x := by
  have h₁ := hf.bound x hx
  have h₂ := hf.bound y hy
  unfold mirror
  omega

theorem Board.flip_near (hf : Board P f) (hx : x∈P) (hh : P.card = 2*h) :
    near h k (mirror P f x) ↔ near h k (f x) := by
  have := hf.bound x hx
  unfold mirror near
  omega

theorem Move.flip (hm : Move P f g i) : Move P (mirror P f) (mirror P g) i :=
  ⟨hm.src.flip,hm.dst.flip,fun hx hy hf hg =>
    (hm.rev hy hx ((hm.src.flip_lt hx hy).mp hf) ((hm.dst.flip_lt hy hx).mp hg)).flip⟩

theorem Band.flip (hb : Band P h f i k) (hf : Board P f) (hh : P.card = 2*h) :
    Band P h (mirror P f) i k :=
  ⟨hb.le,fun hx hy hn he he' =>
    hb.edge hx hy hn ((hf.flip_near hx hh).mp he) ((hf.flip_near hy hh).mp he')⟩

theorem Board.init (hf : Board P f) (hx : x ∈ P) :
    (P.filter fun y => f y < f x).card = f x := by
  simpa [Ungar.bottom] using hf.bottom (hf.bound x hx).le

theorem sep.reverse (hp : sep P) (hx : x ∈ P) :
    slot P (slopeSet P).card x = mirror P (slot P 0) x := by
  have h₁ := hp.board (slopeSet P).card
  have h₂ := (hp.board 0).flip
  rw [←h₁.init hx,←h₂.init hx]
  congr 1
  refine filter_congr (fun y hy => ?_)
  rw [(hp.board 0).flip_lt hy hx,hp.iff hx hy,hp.iff hy hx]
  rcases eq_or_ne x y with rfl|hne
  · simp [precedes_irrefl]
  have ht := (show Edge P (tick P y x) y x from ⟨hy,hx,hne.symm,rfl⟩).bound
  simp [precedes,ht,ht.not_ge]

end Ungar

end Directions
