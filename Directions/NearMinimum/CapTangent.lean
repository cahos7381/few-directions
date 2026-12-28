module

public import Directions.NearMinimum.CapHigh

/-!
# One common direction on a moving tangent

Moving from a tangent intersection towards its first contact cannot
hide any additional vertex. Only finitely many parameters have another
common direction or an old direction for the polar axis.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Chord Cardinal Filter Topology

variable {A : Finset ℂ} {p q t x : ℂ} {h k n : ℕ}

theorem axis_inj (ht : ‖t‖ = 1) (hp : Touch p t) (hq : Touch q t)
    (hp' : p ≠ 0) (hq' : q ≠ 0) (he : code p = code q) : p = q := by
  rw [code,code,div_eq_div_iff (by simpa using hp') (by simpa using hq')] at he
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (unit_ne ht))
  unfold Touch at hp hq
  linear_combination q*hp - p*hq + t^2*he

def closer (p t : ℂ) (s : ℝ) := p + s • (t-p)

theorem closer_proj (x p t : ℂ) (s : ℝ) :
    (x*conj (closer p t s)).re = (1-s)*(x*conj p).re + s*(x*conj t).re := by
  rw [closer,←slide,dot_slide,map_sub,mul_sub,sub_re]
  ring

theorem clearer (hu : Phase.UnitSet A) (ht : t ∈ A) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Clear A p (closer p t s) := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hle : (x*conj p).re ≤ 1 := le_of_not_gt (fun h => hn (mem_cap.mpr ⟨hx,h⟩))
  rw [closer_proj]
  nlinarith [dot_le (hu x hx) (hu t ht)]

theorem closer_touch (ht : ‖t‖ = 1) (h : Touch p t) (s : ℝ) : Touch (closer p t s) t := by
  rw [contact ht,closer_proj,unit_conj ht,one_re,(contact ht).mp h]
  ring

structure TangentMotion (A : Finset ℂ) (p t q : ℂ) : Prop where
  stays : Stable A p q
  clear : Clear A p q
  touch : Touch q t
  other : ∀ x ∈ A, x ≠ t → fan q x ∉ codes A
  axis : code q ∉ codes A

theorem Focus.motion (a : Focus A p k) (ht : t ∈ A) (h : Touch p t)
    {R : ℂ → Prop} (hR : ∀ᶠ q in 𝓝 p, R q) :
    ∃ s : Set ℝ, Cardinal.mk s = 𝔠 ∧ Set.InjOn (closer p t) s ∧
      ∀ r ∈ s, TangentMotion A p t (closer p t r) ∧ R (closer p t r) := by
  have hcont : Continuous (closer p t) := by unfold closer;fun_prop
  have he : ∀ᶠ r in 𝓝 (0:ℝ), (Stable A p (closer p t r) ∧ R (closer p t r)) ∧ r < 1 := by
    have hv : ∀ᶠ q in 𝓝 (closer p t 0), Stable A p q ∧ R q := by
      rw [closer,zero_smul,add_zero]
      exact a.eventually.and hR
    exact ((hcont.continuousAt (x := 0)).eventually hv).and (gt_mem_nhds zero_lt_one)
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp he
  let S := Set.Ioo (0:ℝ) ε
  have hh {r} (hr : r ∈ S) := hb (y := r) (by rw [Real.dist_eq,sub_zero,abs_of_pos hr.1]; exact hr.2)
  have hi : Set.InjOn (closer p t) S := by
    intro r hr u hu e
    have hne : t-p ≠ 0 := sub_ne_zero.mpr (fun e => a.outside.ne' (e ▸ a.unit _ ht))
    exact smul_left_injective ℝ hne (add_left_cancel e)
  have hm := mk_Ioo_real hε
  have hI : S.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (hm.symm ▸ aleph0_lt_continuum.le))
  have hp (r) (hr : r ∈ S) : ‖closer p t r‖ ≠ 1 := (hh hr).1.1.1.ne'
  have ht' := a.unit _ ht
  have hT (r) := closer_touch ht' h r
  obtain ⟨U,hs,hu,hf⟩ := avoid a.unit ht hi hp (fun r hr => (hT r).fan_eq ht' (hp _ hr)) hI
  have hinj : Set.InjOn (fun r => code (closer p t r)) S := by
    intro r hr u hu e
    have nz (x) (hx : x ∈ S) := norm_pos_iff.mp (zero_lt_one.trans (hh hx).1.1.1)
    exact hi hr hu (axis_inj ht' (hT r) (hT u) (nz _ hr) (nz _ hu) e)
  let B := {r ∈ S | code (closer p t r) ∈ codes A}
  have hb' : B.Finite := (finite_toSet (codes A)).of_injOn (fun _ hx => hx.2)
    (hinj.mono fun _ hx => hx.1)
  have hU : Cardinal.mk U = 𝔠 := hu.trans hm
  have hIU : U.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (hU.symm ▸ aleph0_lt_continuum.le))
  refine ⟨U \ B,(mk_sdiff_eq_left_of_finite hIU hb').trans hU,
    hi.mono (Set.sdiff_subset.trans hs),?_⟩
  intro r hr
  have hr' := hs hr.1
  have hf' := hh hr'
  exact ⟨⟨hf'.1.1,clearer a.unit ht hr'.1.le hf'.2.le,hT r,hf _ hr.1,
    fun e => hr.2 ⟨hr',e⟩⟩,hf'.1.2⟩


theorem regular_focus (hh : 2*k+3 ≤ h) : Focus (roots h) (Twin.pole h (k+1)) k := by
  have a : Twin.Short h (k+1) := ⟨by omega,by omega⟩
  exact ⟨fun _ hx => roots_unit a.pos hx,by rw [card_roots a.pos];omega,
    a.radius,a.contacts,by change (Twin.arc _ _).card = _;rw [a.pieces];omega⟩

theorem all_three_aux (hh : 4 ≤ h) (hk : 2*k+3 ≤ h) :
    Cardinal.mk (multiClasses (h+1) k (2*h-1)) = 𝔠 := by
  have a := regular_focus hk
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := a.contacts
  obtain ⟨S,hS,hi,hf⟩ := a.motion ht ht' (R := fun _ => True) (Eventually.of_forall fun _ => trivial)
  refine many_marked (span_plane a.unit.general a.size) hS _ (fun r => insert
    (closer (Twin.pole h (k+1)) t r) (roots h)) hi
    (fun _ _ => subset_insert ..) (fun _ _ => mem_insert_self ..) ?_
  intro r hr
  have b := (hf r hr).1
  have ho := b.stays.1.ne'
  obtain ⟨hg,hc⟩ := tangent_count hh ht ho (b.touch.fan_eq (a.unit _ ht) ho) b.other
  have hn : closer (Twin.pole h (k+1)) t r ∉ roots h := fun h => ho (a.unit _ h)
  exact ⟨_,hg,by rw [card_insert_of_notMem hn,card_roots (by omega : 0 < h)],
    by rw [a.exact_inner b.stays b.clear hg,a.count],hc,rfl⟩

theorem all_high_from_three {m : ℕ} (hn : 5 ≤ n) (hk : 2*k+4 ≤ n)
    (hl : 2*n ≤ m+3) (hu : m ≤ n.choose 2) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  rcases hl.eq_or_lt with e|e
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [show m = 2*a-1 by omega]
    exact all_three_aux (by omega) (by omega)
  exact all_high hk (by omega) hu

end Moving

end Directions
