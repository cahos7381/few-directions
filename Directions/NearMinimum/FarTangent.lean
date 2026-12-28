module

public import Directions.NearMinimum.FreePoles

/-!
# A point far out on the tangent at 1
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Chord Cardinal Filter Topology

variable {A : Finset ℂ} {x : ℂ} {h : ℕ} {s : ℝ}

def north (A : Finset ℂ) := A.filter fun x => 0 < x.im

def distant (s : ℝ) : ℂ := ⟨1,s⟩

theorem north_half (hh : 0 < h) (he : Even h) : 2*(north (roots h)).card+2 = h := by
  let N := north (roots h)
  let S := N.image (-·)
  have hs : S.card = N.card := card_image_of_injective _ neg_injective
  have hm (x : ℂ) : x ∈ S ↔ x ∈ roots h ∧ x.im < 0 := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,hpos⟩ := mem_filter.mp hy
      exact ⟨neg_root hh he hy,by rwa [neg_im,neg_lt_zero]⟩
    exact fun hx => mem_image.mpr ⟨-x,mem_filter.mpr ⟨neg_root hh he hx.1,
      by rw [neg_im,neg_pos];exact hx.2⟩,neg_neg _⟩
  have hd : Disjoint N S :=
    disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2.not_ge ((hm _).mp hy).2.le
  let D : Finset ℂ := {1,-1}
  have hsub : D ⊆ roots h := insert_subset (one_mem_roots hh)
    (singleton_subset_iff.mpr (neg_root hh he (one_mem_roots hh)))
  have he' : N ∪ S = roots h \ D := by
    ext x
    simp only [mem_union,hm,N,north,mem_filter,Finset.mem_sdiff,D,mem_insert,mem_singleton]
    constructor
    · rintro (⟨hx,hi⟩|⟨hx,hi⟩) <;> refine ⟨hx,?_⟩ <;> rintro (rfl|rfl) <;> simp at hi
    rintro ⟨hx,hx'⟩
    rcases lt_trichotomy 0 x.im with ht|ht|ht
    · exact Or.inl ⟨hx,ht⟩
    · have hu := normSq_eq_norm_sq x
      rw [roots_unit hh hx,normSq_apply,←ht,zero_mul,add_zero,←pow_two] at hu
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with hr|hr
      · exact (hx' (Or.inl (Complex.ext hr ht.symm))).elim
      exact (hx' (Or.inr (Complex.ext hr (by rw [neg_im,one_im,neg_zero,ht])))).elim
    exact Or.inr ⟨hx,ht⟩
  have hc := congrArg Finset.card he'
  have hc' : D.card = 2 := card_pair (by norm_num)
  rw [card_union_of_disjoint hd,hs,card_sdiff_of_subset hsub,hc',card_roots hh] at hc
  have := card_le_card hsub
  rw [card_roots hh] at this
  change 2*N.card+2=h
  omega

theorem distant_out (hs : 0 < s) : 1 < ‖distant s‖ := by
  have h := normSq_eq_norm_sq (distant s)
  rw [normSq_apply] at h
  change 1*1+s*s = ‖distant s‖^2 at h
  nlinarith [norm_nonneg (distant s)]

theorem distant_touch (s : ℝ) : Touch (distant s) 1 := by
  rw [contact (norm_one : ‖(1:ℂ)‖=1),one_mul,conj_re];rfl

theorem distant_hidden (ha : (1 : ℂ) ∈ A) (hb : (-1 : ℂ) ∈ A) (hx : ‖x‖ = 1)
    (hp : 0 < x.im) (hs : 0 < s) (hl : 2*x.im < s*(1+x.re)) :
    ¬Vertex (insert (distant s) A) x := by
  have hr : x.re < 1 := by
    have h := dot_lt hx (norm_one (α := ℂ)) (by rintro rfl;simp at hp)
    simpa using h
  have hn : distant s ≠ x := fun e => (distant_out hs).ne' (e.symm ▸ hx)
  have hleft : 0 < (1-x.re)/2 := by linarith
  have hright : 0 < (1+x.re)/2-x.im/s := by
    rw [sub_pos,div_lt_iff₀ hs]
    nlinarith
  refine three_points (mem_insert_self ..) (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    hn (div_pos hp hs) hright hleft (by ring) ?_
  apply Complex.ext <;> simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul,neg_re,neg_im,
    one_re,one_im,distant] <;> field_simp <;> ring


theorem far (hu : Phase.UnitSet A) : ∀ᶠ s : ℝ in atTop,
    0 < s ∧ ∀ x ∈ north A, 2*x.im < s*(1+x.re) := by
  apply (eventually_gt_atTop _).and
  apply (eventually_all_finset _).mpr
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  have hnot : x ≠ -1 := by rintro rfl;simp at hp
  have hr : 0 < 1+x.re := by
    have h := dot_lt (hu _ hx) (show ‖(-1:ℂ)‖ = 1 by simp) hnot
    simp at h
    linarith
  exact (eventually_gt_atTop (2*x.im/(1+x.re))).mono fun _ h => (div_lt_iff₀ hr).mp h

theorem far_inner (hu : Phase.UnitSet A) (ha : (1 : ℂ) ∈ A) (hb : (-1 : ℂ) ∈ A)
    (hc : 3 ≤ A.card) (hs : 0 < s) (hl : ∀ x ∈ north A, 2*x.im < s*(1+x.re))
    (hg : General (insert (distant s) A)) :
    innerPoints (insert (distant s) A) = north A := by
  have ho := distant_out hs
  have hn : distant s ∉ A := fun hm => ho.ne' (hu _ hm)
  have ht : 3 ≤ (insert (distant s) A).card := by rw [card_insert_of_notMem hn];omega
  apply Subset.antisymm
  · intro x hx
    have hn := inner_not_vertex hx
    have hm := (mem_inner.mp hx).1
    rcases mem_insert.mp hm with e|hx'
    · subst x
      refine (hn (furthest hg hm (norm_pos_iff.mp (zero_lt_one.trans ho)) ?_)).elim
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact le_rfl
      exact (hu _ hy).le.trans ho.le
    refine mem_filter.mpr ⟨hx',?_⟩
    by_contra! he
    apply hn (unit_visible hg hm (hu _ hx') ?_)
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · right
      simp only [mul_re,conj_re,conj_im,distant]
      have h := re_le_norm x
      rw [hu _ hx'] at h
      nlinarith
    exact Or.inl (hu _ hy)
  intro x hx
  obtain ⟨hm,hp⟩ := mem_filter.mp hx
  refine mem_inner.mpr ⟨mem_insert_of_mem hm,?_⟩
  by_contra hi
  exact distant_hidden ha hb (hu _ hm) hp hs (hl _ hx)
    (hg.vertex_of_not_interior (mem_insert_of_mem hm) hi (hg.hull_interior ht))

theorem end_three {k : ℕ} (hk : 2*k+2 = h) (hh : 4 ≤ h) :
    Cardinal.mk (multiClasses (h+1) k (2*h-1)) = 𝔠 := by
  have h0 : 0 < h := by omega
  have he : Even h := Nat.even_iff.mpr (by omega)
  have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit h0 hx
  have ha := one_mem_roots h0
  have hc : 3 ≤ (roots h).card := by rw [card_roots h0];omega
  obtain ⟨a,hf⟩ := eventually_atTop.1 (far hu)
  have hi : Set.InjOn distant (Set.Ioi a) := fun _ _ _ _ he => congrArg Complex.im he
  have hm := mk_Ioi_real a
  have hI := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (hm.symm ▸ aleph0_lt_continuum.le))
  have ho (r) (hr : r ∈ Set.Ioi a) := (distant_out (hf r hr.le).1).ne'
  have ht (r) (hr : r ∈ Set.Ioi a) := (distant_touch r).fan_eq (hu _ ha) (ho _ hr)
  obtain ⟨U,hs,hu',hgood⟩ := avoid hu ha hi ho ht hI
  refine many_marked (span_plane hu.general hc) (hu'.trans hm) distant
    (fun t => insert (distant t) (roots h)) (hi.mono hs)
    (fun _ _ => subset_insert ..) (fun _ _ => mem_insert_self ..) ?_
  intro t htu
  have hts := hs htu
  obtain ⟨hg,hl⟩ := tangent_count hh ha (ho _ hts) (ht _ hts) (hgood _ htu)
  have hn : distant t ∉ roots h := fun hx => ho _ hts (hu _ hx)
  refine ⟨_,hg,by rw [card_insert_of_notMem hn,card_roots h0],?_,hl,rfl⟩
  obtain ⟨hp,hf'⟩ := hf t hts.le
  rw [far_inner hu ha (neg_root h0 he ha) hc hp hf' hg]
  have := north_half h0 he
  omega

end Moving

end Directions
