module

public import Directions.NearMinimum.Widest

/-!
# A distant point over a longest chord
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving.Widest

open Chord Filter Topology Cardinal

variable {A : Finset ℂ} {t u x p : ℂ} {k : ℕ}

theorem above (a : Widest A t u) (hx : x ∈ up A t u) :
    t.im < x.im ∧ -t.im < x.im := by
  obtain ⟨hx,ht,hu,hp⟩ := mem_up.mp hx
  have h := a.vertical hx ht hu
  exact ⟨lt_of_not_ge (by intro he;nlinarith),lt_of_not_ge (by intro he;nlinarith)⟩

theorem ranked (a : Widest A t u) (hc : 3 ≤ A.card) (hk : k < (up A t u).card) :
    ∃ p, Focus A p k := by
  apply focus_at a.unit hc a.ht (d := I*t)
  · rw [map_mul,conj_I,mul_comm (-I),← mul_assoc,unit_conj (a.unit _ a.ht),
      one_mul,neg_re,I_re,neg_zero]
  apply hk.trans_le
  apply card_le_card
  intro x hx
  obtain ⟨h₁,h₂⟩ := a.above hx
  obtain ⟨hx,ht,hu,_⟩ := mem_up.mp hx
  obtain ⟨h₃,h₄⟩ := a.between _ hx ht hu
  apply mem_filter.mpr
  refine ⟨hx,?_⟩
  rw [map_mul,conj_I,mul_comm (-I),← mul_assoc,mul_neg,neg_re,mul_I_re,neg_neg,
    mul_im,conj_re,conj_im]
  nlinarith [mul_pos (sub_pos.mpr h₁) (by linarith : 0 < t.re+x.re),
    mul_pos (by linarith : 0 < x.im+t.im) (sub_pos.mpr h₄)]

/-- The height and the two sloping sides specify an open set of poles. -/
def accepts (A : Finset ℂ) (t u p : ℂ) :=
  1 < ‖p‖ ∧ -t.re < p.re ∧ p.re < t.re ∧
  (∀ x ∈ up A t u, 0 < turn t p x ∧ 0 < turn p u x) ∧
  ∀ x ∈ ((A.erase t).erase u) \ up A t u, (x*conj p).re < 1

theorem accepts_open (A : Finset ℂ) (t u : ℂ) : IsOpen {p | accepts A t u p} := by
  simp only [accepts,Set.ofPred_and,Set.ofPred_forall]
  refine (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_biInter_finset ?_).inter (isOpen_biInter_finset ?_))))
  · intro x _
    unfold turn det
    exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))
  intro x _
  exact isOpen_lt (by fun_prop) continuous_const

def high (s : ℝ) : ℂ := ⟨0,s⟩

theorem accepts_above (a : Widest A t u) : ∀ᶠ s : ℝ in atTop, accepts A t u (high s) := by
  have hside : ∀ᶠ s : ℝ in atTop, ∀ x ∈ up A t u,
      0 < turn t (high s) x ∧ 0 < turn (high s) u x := by
    apply (eventually_all_finset _).mpr
    intro x hx
    obtain ⟨hx,ht,hu,_⟩ := mem_up.mp hx
    obtain ⟨h₁,h₂⟩ := a.between _ hx ht hu
    have h₃ : 0 < t.re + x.re := by linarith
    have h₄ := sub_pos.mpr h₂
    apply ((eventually_gt_atTop ((t.re*x.im-t.im*x.re)/(t.re-x.re))).and
      (eventually_gt_atTop ((t.re*x.im+t.im*x.re)/(t.re+x.re)))).mono
    intro s hs
    have h₅ := (div_lt_iff₀ h₄).mp hs.1
    have h₆ := (div_lt_iff₀ h₃).mp hs.2
    simp only [turn,det,sub_re,sub_im,high,a.height,a.left]
    constructor <;> nlinarith
  apply (hside.and (eventually_gt_atTop 1)).mono
  intro s hs
  have ht := a.pos
  have hn : s ≤ ‖high s‖ :=
    le_trans (le_abs_self _) (abs_im_le_norm (high s))
  refine ⟨hs.2.trans_le hn,neg_lt_zero.mpr ht,ht,hs.1,?_⟩
  intro x hx
  obtain ⟨hy,hne⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hu,hy⟩ := mem_erase.mp hy
  obtain ⟨ht,hy⟩ := mem_erase.mp hy
  have hle : x.im ≤ 0 := le_of_not_gt fun h => hne (mem_up.mpr ⟨hy,ht,hu,h⟩)
  simp only [mul_re,conj_re,conj_im,high]
  nlinarith [hs.2]


theorem exact_set (a : Widest A t u) (h : accepts A t u p) (hg : General (insert p A))
    (ha : 3 ≤ A.card) : innerPoints (insert p A) = up A t u := by
  have ho := h.1
  have hn : p ∉ A := fun hp => ho.ne' (a.unit _ hp)
  have hc : 3 ≤ (insert p A).card := by rw [card_insert_of_notMem hn];omega
  have hb (x : ℂ) (hx : x ∈ insert p A) : u.re ≤ x.re ∧ x.re ≤ t.re := by
    rw [a.left]
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨h.2.1.le,h.2.2.1.le⟩
    by_cases ht : x = t
    · rw [ht];exact ⟨by linarith [a.pos],le_rfl⟩
    by_cases hu : x = u
    · rw [hu,a.left];exact ⟨le_rfl,by linarith [a.pos]⟩
    exact ⟨(a.between _ hx ht hu).1.le,(a.between _ hx ht hu).2.le⟩
  apply Subset.antisymm
  · intro x hx
    have hm := (mem_inner.mp hx).1
    have hnv := inner_not_vertex hx
    rcases mem_insert.mp hm with rfl|hx'
    · refine (hnv (furthest hg hm (norm_pos_iff.mp (zero_lt_one.trans ho)) ?_)).elim
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact le_rfl
      exact (a.unit _ hy).le.trans ho.le
    by_cases ht : x = t
    · subst x
      exact (hnv (hg.vertex_max hm (fun y hy => (hb y hy).2))).elim
    by_cases hu : x = u
    · subst x
      apply (hnv (vertex_axis hg hm (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) ?_)).elim
      intro y hy
      simpa using (hb y hy).1
    by_contra he
    apply hnv (unit_visible hg hm (a.unit _ hx') ?_)
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact Or.inr (h.2.2.2.2 x (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu,
        mem_erase.mpr ⟨ht,hx'⟩⟩,he⟩)).le
    exact Or.inl (a.unit _ hy)
  intro x hx
  have hside := h.2.2.2.1 _ hx
  have hb := (a.above hx).1
  have ht : 0 < turn u t x := by
    simp only [turn,det,sub_re,sub_im,a.height,a.left]
    nlinarith [a.pos]
  obtain ⟨hx',he,_,_⟩ := mem_up.mp hx
  have hm : x ∈ insert p A := mem_insert_of_mem hx'
  refine mem_inner.mpr ⟨hm,?_⟩
  by_contra hi
  exact OpenConics.triangle (mem_insert_of_mem a.ht) (mem_insert_self ..) (mem_insert_of_mem a.hu)
    he.symm hside.2 ht hside.1 (hg.vertex_of_not_interior hm hi (hg.hull_interior hc))

theorem many (a : Widest A t u) (ha : 3 ≤ A.card) :
    Cardinal.mk (multiClasses (A.card+1) (up A t u).card ((lines A).card+A.card)) = 𝔠 := by
  obtain ⟨s,hs⟩ := a.accepts_above.exists
  obtain ⟨S,hS,f,hi,hf⟩ := fresh_family A (accepts_open A t u) ⟨_,hs⟩
  refine many_marked (span_plane a.unit.general ha) hS f (fun i => insert (f i) A)
    hi (fun _ _ => subset_insert ..) (fun _ _ => mem_insert_self ..) ?_
  intro i h
  obtain ⟨ha',hfr⟩ := hf i h
  have hg := Filling.general_fan a.unit hfr.inj
  exact ⟨_,hg,card_insert_of_notMem hfr.1,congrArg _ (a.exact_set ha' hg ha),hfr.count,rfl⟩

end Moving.Widest

end Directions
