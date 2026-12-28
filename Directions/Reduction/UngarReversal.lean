module

public import Directions.Reduction.UngarSlots

/-!
# Each sweep step reverses disjoint intervals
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

theorem sep.code_at (hp : sep P) (he : Edge P i x y) : wrap (slope x y) = Directions.code (y-x) := by
  rcases lt_or_gt_of_ne (hp.ne he.fst he.snd he.ne) with h|h
  · exact slope_code h
  rw [slope_symm,slope_code h,code_sub_swap]

theorem sep.join (hp : sep P) (ha : Edge P i x y) (hb : Edge P i x z) (hne : y ≠ z) :
    Edge P i y z := by
  have he : code (y-x) = code (z-x) := by rw [←hp.code_at ha,←hp.code_at hb,ha.same hb]
  have hd := (code_eq_iff_det (sub_ne_zero.mpr ha.ne.symm) (sub_ne_zero.mpr hb.ne.symm)).mp he
  have he' : code (z-y) = code (y-x) := by
    rw [code_eq_iff_det (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr ha.ne.symm)]
    simp only [det,sub_re,sub_im] at *
    linarith
  refine ⟨ha.snd,hb.snd,hne,?_⟩
  unfold tick slope
  rw [he']
  exact ha.at_tick

structure Move (P : Finset ℂ) (f g : ℂ → ℕ) (i : ℕ) : Prop where
  src : Board P f
  dst : Board P g
  rev : ∀ {x y}, x∈P → y∈P → f x < f y → g y < g x → Edge P i x y

theorem Move.swap (h : Move P f g i) : Move P g f i :=
  ⟨h.dst,h.src,fun hx hy hxy hyx => (h.rev hy hx hyx hxy).flip⟩

theorem sep.shift (hp : sep P) (i : ℕ) : Move P (slot P i) (slot P (i+1)) i := by
  refine ⟨hp.board i,hp.board _,fun {x y} hx hy hf hg =>
    ⟨hx,hy,ne_of_apply_ne (slot P i) hf.ne,?_⟩⟩
  rw [hp.iff hx hy] at hf
  rw [hp.iff hy hx,precedes,tick_symm P y x] at hg
  rcases hf with ⟨h,k⟩|⟨h,k⟩ <;> rcases hg with ⟨h',k'⟩|⟨h',k'⟩ <;>
    first | exact False.elim (h.not_gt h') | omega

theorem Move.inside (hm : Move P f g i) (hp : sep P)
    (hx : x∈P) (hy : y∈P) (hz : z∈P) (hxz : f x < f z) (hzy : f z < f y)
    (hyx : g y < g x) : Edge P i x z := by
  rcases lt_or_ge (g z) (g x) with h|h
  · exact hm.rev hx hz hxz h
  exact hp.join (hm.rev hx hy (hxz.trans hzy) hyx).flip
    (hm.rev hz hy hzy (hyx.trans_le h)).flip (ne_of_apply_ne f hxz.ne)

end Ungar

end Directions
