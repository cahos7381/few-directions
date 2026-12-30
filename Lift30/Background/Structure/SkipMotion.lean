module

public import Lift30.Background.Structure.SkipCount

/-!
# Moving both poles on opposite secants
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Skip

open Cardinal Filter Topology Chord

variable {n j : ℕ} {p q x y z : ℂ}

theorem on_secant (hc : Through p x y) (hx : ‖x‖ = 1) (r : ℝ) :
    Through (Moving.closer p x r) x y := by
  unfold Through at hc ⊢
  rw [Moving.closer,real_smul,map_add,map_mul,conj_ofReal,map_sub]
  linear_combination (1-(r:ℂ))*hc + (r:ℂ)*y*unit_conj hx

theorem same_line (hp : p ≠ q) (hx : x ≠ p) (hy : x ≠ q)
    (he : fan p x = fan q x) : fan p x = code (q-p) := by
  have h (a b : ℂ) : fan a b = fan b a := code_sub_swap ..
  rw [h,h q] at he
  rw [h,fan_chord hx hy hp he]

theorem fixed_fan (a : Window n j) (b : Position n j q)
    (ht : Through q (left n j) (right n j))
    (hz : z ∈ insert 0 (roots n)) (hl : z ≠ left n j) (hr : z ≠ right n j) :
    fan q z ≠ fan q (left n j) := by
  have hx := roots_unit a.pos a.hL
  intro e
  rcases mem_insert.mp hz with rfl|hz
  · have he : code q = -(left n j*right n j) := by
      rw [fan,zero_sub,code_neg,ht.fan_eq hx b.outside.ne'] at e
      exact e
    rw [code,div_eq_iff (by simpa using b.nz)] at he
    apply a.separate
    apply eq_neg_iff_add_eq_zero.mpr
    unfold Through at ht
    linear_combination he-ht
  have hc := Twin.secant_of_fan b.outside.ne' hx (roots_unit a.pos hz) hl.symm e.symm
  exact hr (through_unique b.outside.ne' hx hc ht)

theorem axis_at_zero (q : ℂ) : fan q 0 = code q := by rw [fan,zero_sub,code_neg]

theorem Window.sweep (a : Window n j) {f : ℝ → ℂ} {S : Set ℝ} (hi : Set.InjOn f S)
    (hb : ∀ r ∈ S, Position n j (f r)) (ht : ∀ r ∈ S, Through (f r) (left n j) (right n j))
    (hz : z ∈ insert 0 (roots n)) (hl : z ≠ left n j) (hr : z ≠ right n j) :
    Set.InjOn (fun r => fan (f r) z) S := by
  intro r h u k e
  by_contra hn
  have hd := fun h' => hn (hi h k h')
  have ht' (r) (hr : r ∈ S) := (ht r hr).fan_eq (roots_unit a.pos a.hL) (hb r hr).outside.ne'
  have hn' (x) (hx : x ∈ insert 0 (roots n)) (r) (hr : r ∈ S) : x ≠ f r := by
    rintro rfl
    rcases mem_insert.mp hx with h|h
    · exact (hb r hr).nz h
    exact (hb r hr).outside.ne' (roots_unit a.pos h)
  have hm : left n j ∈ insert 0 (roots n) := mem_insert_of_mem a.hL
  exact fixed_fan a (hb _ h) (ht _ h) hz hl hr
    ((same_line hd (hn' _ hz r h) (hn' _ hz u k) e).trans
      (same_line hd (hn' _ hm r h) (hn' _ hm u k) ((ht' r h).trans (ht' u k).symm)).symm)


def Clean (n j : ℕ) (q : ℂ) : Prop :=
  ∀ z ∈ insert 0 (roots n), z ≠ left n j → z ≠ right n j → fan q z ∉ roots n

theorem Clean.shape (hd : Clean n j q) (a : Window n j) (b : Position n j q)
    (ht : Through q (left n j) (right n j)) : OneSecant n j q := by
  refine ⟨b,ht,?_⟩
  intro z hz w hw h _
  by_cases hl : z = left n j
  · subst z
    exact Or.inl ⟨rfl,through_unique b.outside.ne' (roots_unit a.pos a.hL) h ht⟩
  by_cases hr : z = right n j
  · subst z
    exact Or.inr ⟨rfl,through_unique b.outside.ne' (roots_unit a.pos a.hR) h ht.swap⟩
  exact (hd _ (mem_insert_of_mem hz) hl hr
    ((Trim.root_fan a.pos a.even b.outside.ne' hz).mpr ⟨_,hw,h⟩)).elim

theorem Clean.count (hd : Clean n j q) (a : Window n j) (b : Position n j q)
    (ht : Through q (left n j) (right n j)) :
    (lines (figure n j q)).card = 2*n-1 := by
  have h := hd 0 (mem_insert_self ..) (unit_ne (roots_unit a.pos a.hL)).symm
    (unit_ne (roots_unit a.pos a.hR)).symm
  rw [axis_at_zero] at h
  exact (hd.shape a b ht).no_contact a h fun _ hx => hd _ (mem_insert_of_mem hx)

theorem Window.avoid (a : Window n j) {f : ℝ → ℂ} {S : Set ℝ}
    (hS : Cardinal.mk S = 𝔠) (hi : Set.InjOn f S)
    (hb : ∀ r ∈ S, Position n j (f r)) (ht : ∀ r ∈ S, Through (f r) (left n j) (right n j)) :
    ∃ U ⊆ S, Cardinal.mk U = 𝔠 ∧ ∀ r ∈ U, Clean n j (f r) := by
  let B (x : ℂ) := {r ∈ S | fan (f r) x ∈ roots n}
  let T := insert 0 (roots n) \ {left n j,right n j}
  have he (x : ℂ) (hx : x ∈ T) : (B x).Finite := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    rw [mem_insert,mem_singleton,not_or] at hn
    have hinj := a.sweep hi hb ht hx hn.1 hn.2
    exact (finite_toSet (roots n)).of_injOn (fun _ hr => hr.2) (hinj.mono (fun _ hr => hr.1))
  let V := ⋃ x ∈ (↑T : Set ℂ), B x
  have hf : V.Finite := (finite_toSet T).biUnion he
  have hI : S.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (hS.symm ▸ aleph0_lt_continuum.le))
  refine ⟨S \ V,Set.sdiff_subset,(mk_sdiff_eq_left_of_finite hI hf).trans hS,?_⟩
  intro r hr x hx hn hn' hbad
  exact hr.2 (Set.mem_iUnion₂.mpr ⟨x,mem_sdiff.mpr ⟨hx,by simp [hn,hn']⟩,hr.1,hbad⟩)

theorem Window.many (a : Window n j) :
    Cardinal.mk (multiClasses n (2*j-1) (2*n-1)) = 𝔠 := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp a.near
  let S := Set.Ioo (0:ℝ) ε
  let f := Moving.closer (pole n j) (left n j)
  have hh (r) (hr : r ∈ S) : Position n j (f r) :=
    hb (y := r) (by rw [Real.dist_eq,sub_zero,abs_of_pos hr.1];exact hr.2) hr.1
  have hi : Set.InjOn f S := by
    intro r hr u hu e
    have hne : left n j - pole n j ≠ 0 := sub_ne_zero.mpr
      (fun e => a.outside.ne' (e ▸ roots_unit a.pos a.hL))
    exact smul_left_injective ℝ hne (add_left_cancel e)
  have ht (r) (_ : r ∈ S) : Through (f r) (left n j) (right n j) :=
    on_secant a.through (roots_unit a.pos a.hL) r
  obtain ⟨U,hs,hu,hf⟩ := a.avoid (mk_Ioo_real hε) hi hh ht
  have hA := Moving.span_plane (a.retained.unit a.pos).general
    (by have := a.count;have := a.size;omega)
  refine Moving.many_marked hA hu f (fun r => figure n j (f r)) (hi.mono hs)
    (fun _ _ => Trim.sub ..) (fun _ _ => Trim.plus ..) ?_
  intro r hr
  have b := hh _ (hs hr)
  have h := ht _ (hs hr)
  have hg := ((hf _ hr).shape a b h).general a
  exact ⟨_,hg,b.size a,b.count a hg,(hf _ hr).count a b h,rfl⟩

end Skip

end Directions
