module

public import Directions.Occupancy.SmallShifts

/-!
# Missing squares in a subgroup of small expansion

In an odd group a coset with sufficiently many missing squares leaves
every other occupied coset dense. This forces all missing squares into
that one coset. A count of three product cosets handles the two-coset
case without losing a constant.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {V X H T : Finset ℂˣ} {u v w : ℂˣ}

def Spread (V X : Finset ℂˣ) : Prop :=
  ∀ H ⊆ V, IsFiniteSubgroup H → ¬ V ⊆ H → ∀ u ∈ X, ∃ v ∈ X, v ∉ translate u H

variable {b : ℕ}

structure Layers (V X H : Finset ℂˣ) (b : ℕ) : Prop where
  slack : b ≤ 1
  ambient : IsFiniteSubgroup V
  neg : (-1 : ℂˣ) ∉ V
  sub : X ⊆ V
  period : IsFiniteSubgroup H
  within : H ⊆ V
  proper : ¬ V ⊆ H
  growth : (X*H).card ≤ X.card + H.card + b
  spread : Spread V X
  tight : (restricted X).card+1 ≤ 2*X.card

theorem restricted_mono (hs : T ⊆ X) : restricted T ⊆ restricted X := by
  intro z hz
  obtain ⟨a,ha,b,hb,hne,rfl⟩ := mem_restricted.mp hz
  exact mul_mem_restricted (hs ha) (hs hb) hne

theorem odd_free (hv : IsFiniteSubgroup V) (hn : (-1 : ℂˣ) ∉ V) :
    Signed.Free (-1 : ℂˣ) V := by
  intro x hx h
  have := hv.mul_mem h (hv.inv_mem hx)
  rw [mul_inv_cancel_right] at this
  exact hn this

theorem owner_wang (hv : IsFiniteSubgroup V) (hn : (-1 : ℂˣ) ∉ V)
    (hs : T ⊆ V) (hu : u ∈ owners T) : 2*T.card ≤ (restricted T).card+3 := by
  have hunit : UnitSet (coords T) := by
    intro z hz
    have := coords_mono hs hz
    rw [hv.coords_eq_roots] at this
    exact roots_unit (card_pos.mpr hv.nonempty) this
  obtain ⟨hu,hmiss⟩ := mem_owners.mp hu
  refine Approximation.circle_bound hunit hu ?_
  intro a ha b hb he
  have hab : a = b := by
    by_contra hne
    exact hmiss (mem_restricted.mpr ⟨a,ha,b,hb,hne,he⟩)
  subst b
  have he' := (sign.roots _ _ he).resolve_right (fun e => odd_free hv hn _ (hs hu) (e ▸ hs ha))
  exact ⟨he',he'⟩

theorem Layers.local_bound (h : Layers V X H b) (hu : u ∈ owners X) :
    2*(fibre X H u).card + (fibre (owners X) H u).card ≤ H.card + 3 := by
  let C := fibre X H u
  let B := fibre (owners X) H u
  have hs : C ⊆ X := inter_subset_left
  have ht : C ⊆ translate u H := inter_subset_right
  have hb : B ⊆ C := inter_subset_inter owners_sub (Subset.refl _)
  have ho (x : ℂˣ) (hx : x ∈ B) : x ∈ owners C :=
    mem_owners.mpr ⟨hb hx,fun e =>
      (mem_owners.mp (mem_inter.mp hx).1).2 (restricted_mono hs e)⟩
  have hm : Signed.diagonal B ⊆ missing C := by
    rw [missing_from_owners]
    exact image_mono _ (show B ⊆ owners C from fun _ => ho _)
  have hloc := owner_wang h.ambient h.neg (hs.trans h.sub)
    (ho u (mem_inter.mpr ⟨hu,self_mem_translate h.period.one_mem⟩))
  have hc := card_le_card (mul_subset_mul ht ht)
  rw [h.period.mul_coset,card_translate] at hc
  have he := card_le_card hm
  rw [((odd_free h.ambient h.neg).mono (hb.trans (hs.trans h.sub))).diagonal_card sign] at he
  have := missing_card C
  change 2*C.card + B.card ≤ _
  omega

theorem Layers.thin (h : Layers V X H b) (hu : u ∈ owners X) :
    2*(fibre X H u).card ≤ H.card+2 := by
  by_contra! hc
  exact (mem_owners.mp hu).2 (filled (u := u) (v := u) (A := X)
    h.period (by omega) (self_mem_translate h.period.one_mem))

theorem Layers.mates (h : Layers V X H b) (hu : u ∈ owners X)
    (hrich : 4+2*b < (fibre (owners X) H u).card) (hv : v ∈ X) (hne : v ∉ translate u H) :
    H.card+2 < 2*(fibre X H v).card := by
  have hc := h.local_bound hu
  have he := pair_bound h.period hv (owners_sub hu) (fun e => hne ((power_eq h.period).mp e))
  change X.card + 2*H.card ≤ (fibre X H v).card + (fibre X H u).card + (X*H).card at he
  have := h.growth
  have := odd_subgroup h.period (fun he => h.neg (h.within he))
  rw [Nat.odd_iff] at this
  omega

theorem Layers.single (h : Layers V X H b) (hu : u ∈ owners X)
    (hrich : 4+2*b < (fibre (owners X) H u).card) : owners X ⊆ fibre X H u := by
  refine fun v hv => mem_inter.mpr ⟨owners_sub hv,?_⟩
  by_contra he
  exact (not_lt_of_ge (h.thin hv)) (h.mates hu hrich (owners_sub hv) he)

theorem Layers.power_ne_sq (h : Layers V X H b) (hu : u ∈ X) (hv : v ∈ X)
    (hn : power H.card u ≠ power H.card v) :
    power H.card (u*u) ≠ power H.card (v*v) := by
  intro he
  let f : ℂˣ →* ℂˣ := powMonoidHom H.card
  have hf : f u * f u = f v * f v := by
    rw [← map_mul,← map_mul]
    exact Units.ext he
  have h₁ : f u ∈ V := h.ambient.subgroup.pow_mem (h.sub hu) H.card
  have h₂ : f v ∈ V := h.ambient.subgroup.pow_mem (h.sub hv) H.card
  rcases sign.roots _ _ hf with e|e
  · exact hn (congrArg Units.val e)
  exact odd_free h.ambient h.neg _ h₂ (e ▸ h₁)

theorem disjoint_powers (hh : IsFiniteSubgroup H) (hn : power H.card u ≠ power H.card v) :
    Disjoint (translate u H) (translate v H) := by
  refine hh.disjoint_of_ne fun he => hn ((power_eq hh).mpr ?_)
  exact he ▸ self_mem_translate hh.one_mem

theorem Layers.three_products (h : Layers V X H b) (hu : u ∈ owners X)
    (hv : v ∈ X) (hne : v ∉ translate u H) (hl : H.card+2 < 2*(fibre X H v).card) :
    2*(fibre X H u).card + (fibre X H v).card + H.card ≤ (restricted X).card + 3 := by
  let C := fibre X H u
  let D := fibre X H v
  have hs : C ⊆ X := inter_subset_left
  have ht : C ⊆ translate u H := inter_subset_right
  have hw : D ⊆ translate v H := inter_subset_right
  have hx := owners_sub hu
  have hf := h.period
  have hn : power H.card u ≠ power H.card v := fun e => hne ((power_eq hf).mp e.symm)
  have hc : u ∈ owners C := mem_owners.mpr
    ⟨mem_inter.mpr ⟨hx,self_mem_translate hf.one_mem⟩,
     fun he => (mem_owners.mp hu).2 (restricted_mono hs he)⟩
  have hb := owner_wang h.ambient h.neg (hs.trans h.sub) hc
  have he : restricted C ⊆ translate (u*u) H :=
    (restricted_subset _).trans ((mul_subset_mul ht ht).trans (hf.mul_coset u u).subset)
  have hd : translate u D ⊆ translate (u*v) H := by
    rw [← translate_trans]
    exact translate_mono _ hw
  have h1 := (disjoint_powers hf (h.power_ne_sq hx hv hn)).mono_left he
  have h2 := (disjoint_powers (u := u*u) (v := u*v) hf (by
    rw [map_mul,map_mul]
    exact fun e => hn (mul_left_cancel₀ (power_ne _ _) e))).mono he hd
  have h3 := (disjoint_powers (u := u*v) (v := v*v) hf (by
    rw [map_mul,map_mul]
    exact fun e => hn (mul_right_cancel₀ (power_ne _ _) e))).mono_left hd
  have h4 : translate u D ⊆ restricted X := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hz
    have hne' : u ≠ y := fun e => hn (by rw [e]; exact power_eq_of_fibre hf hy)
    exact mul_mem_restricted hx (mem_inter.mp hy).1 hne'
  have h5 : translate (v*v) H ⊆ restricted X := filled hf (by omega)
  have hc' := card_le_card (union_subset (union_subset (restricted_mono hs) h4) h5)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h1,h3⟩),
    card_union_of_disjoint h2,card_translate,card_translate] at hc'
  change 2*C.card + D.card + H.card ≤ _
  omega

theorem Layers.rich_bound (h : Layers V X H b) (hu : u ∈ owners X)
    (hrich : 4+2*b < (fibre (owners X) H u).card) :
    3*(owners X).card ≤ X.card+1 := by
  obtain ⟨v,hv,hn⟩ := h.spread H h.within h.period h.proper u (owners_sub hu)
  have hm := h.mates hu hrich hv hn
  have ht := h.three_products hu hv hn hm
  have hh := h.period
  have hc := card_le_card (h.single hu hrich)
  have hb := h.thin hu
  have ho := h.local_bound hu
  have hO := card_le_card (show owners X ⊆ fibre (owners X) H u from
    fun _ he => mem_inter.mpr ⟨he,(mem_inter.mp (h.single hu hrich he)).2⟩)
  have hb' := h.slack
  have hg := h.growth
  have he := h.tight
  by_cases hbig : 3*H.card ≤ (X*H).card
  · omega
  have hn' : power H.card u ≠ power H.card v := fun e => hn ((power_eq hh).mp e.symm)
  have hk := card_le_card (union_subset (translate_subset_mul (B := H) (owners_sub hu))
    (translate_subset_mul hv))
  rw [card_union_of_disjoint (disjoint_powers hh hn'),card_translate,card_translate] at hk
  have hq : (X*H).card = 2*H.card := by
    have hd := phases_card hh X
    have hp : 2 ≤ (phases H.card X).card := by
      exact one_lt_card.mpr ⟨_,mem_image_of_mem _ (owners_sub hu),_,mem_image_of_mem _ hv,hn'⟩
    have : (phases H.card X).card < 3 :=
      Nat.lt_of_mul_lt_mul_right (by rw [← hd]; omega : (phases H.card X).card * H.card < 3*H.card)
    rw [hd,show (phases H.card X).card = 2 by omega]
  have := sum_fibres hh (owners_sub hu) hv hn' hq
  omega

theorem Layers.bound (h : Layers V X H b) (hx : 73+64*b ≤ X.card)
    (hl : X.card+1 < 6*(H.card+b)) : 3*(owners X).card ≤ X.card+1 := by
  by_cases hr : ∃ u ∈ owners X, 4+2*b < (fibre (owners X) H u).card
  · obtain ⟨u,hu,hr⟩ := hr
    exact h.rich_bound hu hr
  have hc : (owners X).card ≤ (4+2*b)*(phases H.card X).card := by
    apply card_le_mul_card_image_of_maps_to (f := power H.card) (fun u hu =>
      mem_image_of_mem _ (owners_sub hu))
    intro z hz
    let B := (owners X).filter fun y => power H.card y = z
    by_contra! hbig
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < B.card from (by unfold B; omega))
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    apply hr
    refine ⟨u,hu,hbig.trans_le (card_le_card ?_)⟩
    intro y hy
    obtain ⟨hy,he'⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨hy,(power_eq h.period).mp (he'.trans he.symm)⟩
  have hb' := h.slack
  have ht : (phases H.card X).card < 7+b := by
    apply Nat.lt_of_mul_lt_mul_right (a := H.card)
    rw [← phases_card h.period]
    have := h.growth
    interval_cases b <;> omega
  interval_cases b <;> norm_num at hc ht hx ⊢ <;> omega

/-- Estimate for one colour. The other colour supplies a competitor for
the two-atom problem. -/
theorem effective_owners (hb' : b ≤ 1) (hv : IsFiniteSubgroup V) (hn : (-1 : ℂˣ) ∉ V)
    (hs : X ⊆ V) (hx : 73+64*b ≤ X.card) (hg : Spread V X)
    (ht : (restricted X).card+1 ≤ 2*X.card)
    (hy : TwoAtom.Valid V X T) (hm : (X*T).card ≤ X.card+T.card+b) :
    3*(owners X).card ≤ X.card+1 := by
  obtain ⟨J,hj,hnot,h1,hb,hc,hs'⟩ := TwoAtom.small_witness hv hs (card_pos.mp (by omega)) hy hm
  by_cases h : 6*(J.card+b) ≤ X.card+1
  · have := owners_shift hj hn h1 hb hc
    omega
  rcases hs' with hH|hS
  · have d : Layers V X J b := ⟨hb',hv,hn,hs,hH,hj,hnot,hc,hg,ht⟩
    exact d.bound hx (by omega)
  exact (h (hS.numeric hs hx hc)).elim

theorem three_distinct {Y : Finset ℂˣ} (hy : 3 ≤ Y.card) (hv : v ∈ Y) :
    ∃ y ∈ Y, ∃ z ∈ Y, v ≠ y ∧ v ≠ z ∧ y ≠ z := by
  obtain ⟨y,hy',z,hz,hn⟩ := one_lt_card.mp (show 1 < (Y.erase v).card by
    rw [card_erase_of_mem hv]; omega)
  exact ⟨_,(mem_erase.mp hy').2,_,(mem_erase.mp hz).2,(mem_erase.mp hy').1.symm,
    (mem_erase.mp hz).1.symm,hn⟩

theorem spread_of_many_pairs {Y : Finset ℂˣ} (hv : IsFiniteSubgroup V)
    (hn : (-1 : ℂˣ) ∉ V) (hs : X ∪ Y ⊆ V) (h1 : 1 ∈ X ∪ Y)
    (hg : TwoAtom.Generates V (X ∪ Y)) (hp : ∀ v ∈ Y, ∃ y ∈ Y, ∃ z ∈ Y, v*y ∈ X*X ∧ v*z ∈ X*X ∧ y*z ∈ X*X) : Spread V X := by
  intro H hH hh hnot u hu
  by_contra! h
  have hx : X ⊆ translate u H := fun z hz => h z hz
  let f : ℂˣ →* ℂˣ := powMonoidHom H.card
  have hf : Signed.QuotientBy H f := quotient hh
  have he (v : ℂˣ) (hv' : v ∈ X ∪ Y) : f v ∈ V :=
    hv.subgroup.pow_mem (hs hv') H.card
  have hw (y : ℂˣ) (_hY : y ∈ Y) (z : ℂˣ) (_hz : z ∈ Y) (he : y*z ∈ X*X) :
      f y*f z = f u*f u := by
    rw [← map_mul,← map_mul]
    exact (hf.eq_iff ..).mpr
      ((hh.mul_coset u u).subset (mul_subset_mul hx hx he))
  have hy' : Y ⊆ translate u H := by
    intro v hv'
    obtain ⟨y,hy₁,z,hz,hvy,hvz,hyz⟩ := hp v hv'
    have h₁ := hw v hv' y hy₁ hvy
    have h₂ := hw v hv' z hz hvz
    have h₃ := hw y hy₁ z hz hyz
    have e : f v = f y := mul_right_cancel (h₂.trans h₃.symm)
    rw [← e] at h₁
    refine (hf.eq_iff ..).mp ((sign.roots _ _ h₁).resolve_right ?_)
    intro ht
    apply odd_free hv hn _ (he _ (mem_union_left _ hu))
    rw [← ht]
    exact he _ (mem_union_right _ hv')
  have ht := union_subset hx hy'
  have hbase := hh.coset_eq (ht h1)
  rw [translate_one] at hbase
  exact hnot (hg H hH hh (ht.trans hbase.symm.subset))

theorem spread_of_pairs {Y : Finset ℂˣ} (hv : IsFiniteSubgroup V)
    (hn : (-1 : ℂˣ) ∉ V) (hs : X ∪ Y ⊆ V) (h1 : 1 ∈ X ∪ Y)
    (hg : TwoAtom.Generates V (X ∪ Y)) (hy : 3 ≤ Y.card)
    (hp : restricted Y ⊆ X*X) : Spread V X := by
  refine spread_of_many_pairs hv hn hs h1 hg ?_
  intro v hv'
  obtain ⟨y,hy₁,z,hz,hvy,hvz,hyz⟩ := three_distinct hy hv'
  exact ⟨_,hy₁,_,hz,hp (mul_mem_restricted hv' hy₁ hvy),hp (mul_mem_restricted hv' hz hvz),
    hp (mul_mem_restricted hy₁ hz hyz)⟩

theorem spread_one_extra {Y : Finset ℂˣ} (hv : IsFiniteSubgroup V)
    (hn : (-1 : ℂˣ) ∉ V) (hs : X ∪ Y ⊆ V) (h1 : 1 ∈ X ∪ Y)
    (hg : TwoAtom.Generates V (X ∪ Y)) (hy : 5 ≤ Y.card)
    (hp : (restricted Y \ (X*X)).card ≤ 1) : Spread V X := by
  obtain ⟨d,hd⟩ : ∃ d, ∀ z ∈ restricted Y, z ≠ d → z ∈ X*X := by
    rcases (restricted Y \ (X*X)).eq_empty_or_nonempty with he|⟨d,hd⟩
    · exact ⟨1,fun _ h _ => sdiff_eq_empty_iff_subset.mp he h⟩
    exact ⟨d,fun _ h hn' => by_contra fun hh => hn'
      (card_le_one.mp hp _ (mem_sdiff.mpr ⟨h,hh⟩) _ hd)⟩
  refine spread_of_many_pairs hv hn hs h1 hg ?_
  intro v hv'
  let B := (Y.erase v).erase (d/v)
  have hB : 3 ≤ B.card := by
    have : (Y.erase v).card - 1 ≤ ((Y.erase v).erase (d/v)).card := pred_card_le_card_erase
    rw [card_erase_of_mem hv'] at this
    unfold B
    omega
  have hh (u : ℂˣ) (hu : u ∈ B) : u ∈ Y ∧ v*u ∈ X*X := by
    obtain ⟨hne,h⟩ := mem_erase.mp hu
    obtain ⟨hnv,hy'⟩ := mem_erase.mp h
    exact ⟨hy',hd _ (mul_mem_restricted hv' hy' hnv.symm)
      (fun e => hne (by rw [← e,mul_comm,mul_div_cancel_right]))⟩
  obtain ⟨y,hy'⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((B.erase y).erase (d/y)).card by
    have : (B.erase y).card - 1 ≤ ((B.erase y).erase (d/y)).card := pred_card_le_card_erase
    rw [card_erase_of_mem hy'] at this
    omega)
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  obtain ⟨hnz,hz⟩ := mem_erase.mp hz
  exact ⟨_,(hh y hy').1,_,(hh z hz).1,(hh y hy').2,(hh z hz).2,
    hd _ (mul_mem_restricted (hh y hy').1 (hh z hz).1 hnz.symm)
      (fun e => hne (by rw [← e,mul_comm,mul_div_cancel_right]))⟩


/-- Exclude an endpoint and the at most two partners whose product with
it can be exceptional. Two successive exclusions leave a good triangle. -/
theorem spread_two_extra {Y : Finset ℂˣ} (hv : IsFiniteSubgroup V)
    (hn : (-1 : ℂˣ) ∉ V) (hs : X ∪ Y ⊆ V) (h1 : 1 ∈ X ∪ Y)
    (hg : TwoAtom.Generates V (X ∪ Y)) (hy : 7 ≤ Y.card)
    (hp : (restricted Y \ (X*X)).card ≤ 2) : Spread V X := by
  let E := restricted Y \ (X*X)
  let B := fun v : ℂˣ => insert v (E.image (· / v))
  have hb (v : ℂˣ) : (B v).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans hp))
  have choose (D : Finset ℂˣ) (hd : D.card ≤ 6) : ∃ z ∈ Y, z ∉ D :=
    not_subset.mp (fun h => by have := card_le_card h; omega)
  have good {v z : ℂˣ} (hv : v ∈ Y) (hz : z ∈ Y) (hb : z ∉ B v) : v*z ∈ X*X := by
    by_contra h
    have hn : v ≠ z := fun e => hb (e ▸ mem_insert_self ..)
    have he : v*z ∈ E := mem_sdiff.mpr ⟨mul_mem_restricted hv hz hn,h⟩
    exact hb (mem_insert_of_mem (mem_image.mpr ⟨_,he,by rw [mul_comm,mul_div_cancel_right]⟩))
  refine spread_of_many_pairs hv hn hs h1 hg ?_
  intro v hv'
  obtain ⟨y,hy',hvy⟩ := choose (B v) ((hb v).trans (by decide))
  obtain ⟨z,hz,hz'⟩ := choose (B v ∪ B y) ((card_union_le ..).trans
    (Nat.add_le_add (hb v) (hb y)))
  exact ⟨y,hy',z,hz,good hv' hy' hvy,good hv' hz (fun h => hz' (mem_union_left _ h)),
    good hy' hz (fun h => hz' (mem_union_right _ h))⟩

end Phase

end Directions
