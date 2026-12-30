module

public import Addenda.Counting.Critical28Champion

/-!
# Reconstructing solutions across a distinguished fibre

Lift all outer labels except one isolated anchor, where a prescribed
nonempty inner set is installed. The only partially occupied fibre of
the product set is then the square of the anchor. This construction
works without a maximality or rigidity hypothesis on the product set.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise

namespace Directions.Bands.Critical

open Phase
variable {A T S U V X Y E : Finset ℂ} {h : ℕ} {x y z u v b c : ℂ}

def assemble (h : ℕ) (Y : Finset ℂ) (c : ℂ) (X : Finset ℂ) : Finset ℂ :=
  Phase.lift h (Y.erase c) ∪ X

theorem in_assemble (hh : 0<h) :
    x∈assemble h Y c X ↔ (x^h≠c ∧ x^h∈Y) ∨ x∈X := by
  rw [assemble,mem_union,mem_lift hh,mem_erase]

theorem assembled_units (hh : 0<h) (hy : UnitSet Y) (hx : UnitSet X) :
    UnitSet (assemble h Y c X) := by
  have hu : UnitSet (Y.erase c) := fun _ h => hy _ (mem_erase.mp h).2
  intro z hz
  exact (mem_union.mp hz).elim (fun h => hu.lifted hh _ h) (hx _)

theorem assemble_proj (hh : 0<h) (hy : UnitSet Y) (hm : c∈Y)
    (hne : X.Nonempty) (hc : ∀ x∈X, x^h=c) :
    proj h (assemble h Y c X)=Y := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := in_proj.mp hz
    rcases (in_assemble hh).mp hx with ⟨_,ht⟩|ht
    · exact ht
    rwa [hc _ ht]
  intro hz
  by_cases he : z=c
  · obtain ⟨x,hx⟩ := hne
    exact in_proj.mpr ⟨x,(in_assemble hh).mpr (.inr hx),(hc x hx).trans he.symm⟩
  obtain ⟨x,hx⟩ := root_exists hh (unit_ne (hy _ hz))
  exact in_proj.mpr ⟨x,(in_assemble hh).mpr (.inl (by rw [hx];exact ⟨he,hz⟩)),hx⟩

theorem assemble_slice (hh : 0<h) (hc : ∀ x∈X, x^h=c) :
    slice h (assemble h Y c X) c=X := by
  ext x
  rw [in_slice,in_assemble hh]
  exact ⟨fun h => h.1.resolve_left (fun he => he.1 h.2),
    fun h => ⟨.inr h,hc _ h⟩⟩

theorem assemble_card (hh : 0<h) (hy : UnitSet Y) (hm : c∈Y)
    (hc : ∀ x∈X, x^h=c) :
    (assemble h Y c X).card=(Y.card-1)*h+X.card := by
  have hu : UnitSet (Y.erase c) := fun _ h => hy _ (mem_erase.mp h).2
  have hd : Disjoint (Phase.lift h (Y.erase c)) X := by
    exact disjoint_left.mpr fun x hx hx' =>
      (mem_erase.mp ((mem_lift hh).mp hx)).1 (hc _ hx')
  rw [assemble,card_union_of_disjoint hd,card_lift hh hu,card_erase_of_mem hm]

theorem assemble_products (hh : 0<h) (hy : UnitSet Y) (ha : Alone Y c)
    (hne : X.Nonempty) (hc : ∀ x∈X, x^h=c) :
    assemble h Y c X * assemble h Y c X = assemble h (Y*Y) (c*c) (X*X) := by
  let B := assemble h Y c X
  have he : proj h B=Y := assemble_proj hh hy ha.1 hne hc
  have hmem : ∀ x∈B, x^h∈Y := fun _ h => he.subset (in_proj.mpr ⟨_,h,rfl⟩)
  have hinner : ∀ x∈B, x^h=c → x∈X :=
    fun _ h h' => ((in_assemble hh).mp h).resolve_left (fun hn => hn.1 h')
  have hout : ∀ z u v : ℂ, u∈Y → v∈Y → v≠c → u*v=z^h → z∈B*B := by
    intro z u v hu hv hv' hprod
    obtain ⟨x,hx,hxu⟩ := in_proj.mp (he.symm.subset hu)
    have hn : x≠0 := fun h => unit_ne (hy u hu) (by rw [←hxu,h,zero_pow hh.ne'])
    have hq : (z/x)^h=v := by
      rw [div_pow,hxu,←hprod,mul_div_cancel_left₀ _ (unit_ne (hy u hu))]
    exact mem_mul.mpr ⟨_,hx,z/x,(in_assemble hh).mpr
      (.inl (by rw [hq];exact ⟨hv',hv⟩)),mul_div_cancel₀ _ hn⟩
  ext z
  rw [in_assemble hh]
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy',rfl⟩ := mem_mul.mp hz
    rw [mul_pow]
    by_cases hs : x^h*y^h=c*c
    · exact .inr (mul_mem_mul
        (hinner _ hx (ha.2 _ (hmem _ hx) _ (hmem _ hy') hs))
        (hinner _ hy' (ha.2 _ (hmem _ hy') _ (hmem _ hx) ((mul_comm ..).trans hs))))
    exact .inl ⟨hs,mul_mem_mul (hmem _ hx) (hmem _ hy')⟩
  rintro (⟨hz,ht⟩|ht)
  · obtain ⟨u,hu,v,hv,hp⟩ := mem_mul.mp ht
    by_cases hv' : v=c
    · have hu' : u≠c := fun e => hz (hp.symm.trans (by rw [e,hv']))
      exact hout _ _ _ hv hu hu' ((mul_comm ..).trans hp)
    exact hout _ _ _ hu hv hv' hp
  obtain ⟨x,hx,y,hy',rfl⟩ := mem_mul.mp ht
  exact mul_mem_mul ((in_assemble hh).mpr (.inr hx)) ((in_assemble hh).mpr (.inr hy'))

theorem assemble_solution (hh : 0<h) (hy : Solution Y U) (ha : Alone Y c)
    (hx : Solution X V) (hc : ∀ x∈X, x^h=c) :
    Solution (assemble h Y c X) (assemble h U (c*c) V) := by
  have hne : X.Nonempty := card_pos.mp (by have := hx.width;omega)
  have hu : UnitSet U := by
    rw [←hy.labels]
    intro z hz
    obtain ⟨x,hx,y,hy',rfl⟩ := mem_mul.mp hz
    rw [norm_mul,hy.unit _ hx,hy.unit _ hy',one_mul]
  have hm : c*c∈U := hy.labels.subset (mul_mem_mul ha.1 ha.1)
  have hv : ∀ z∈V, z^h=c*c := by
    rw [←hx.labels]
    intro z hz
    obtain ⟨x,hx,y,hy',rfl⟩ := mem_mul.mp hz
    rw [mul_pow,hc _ hx,hc _ hy']
  refine ⟨assembled_units hh hy.unit hx.unit,?_,?_⟩
  · rw [assemble_products hh hy.unit ha hne hc,hy.labels,hx.labels]
  rw [assemble_card hh hy.unit ha.1 hc,assemble_card hh hu hm hv]
  have hs : U.card-1=2*(Y.card-1) := by have := hy.width;omega
  rw [hs,mul_assoc]
  have := hx.width
  omega

/-- Solving the inner product equation determines one of the two
possible anchor signs for the whole inner set. -/
theorem anchor_for (hx : Solution X V) (hv : ∀ v∈V, v^h=b*b) :
    ∃ c, (c=b ∨ c= -b) ∧ ∀ x∈X, x^h=c := by
  have hne : X.Nonempty := card_pos.mp (by have := hx.width;omega)
  obtain ⟨x,hm⟩ := hne
  have hp (y : ℂ) (hy : y∈X) : x^h*y^h=b*b := by
    rw [←mul_pow]
    exact hv _ (hx.labels.subset (mul_mem_mul hm hy))
  exact ⟨x^h,sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [pow_two,pow_two,hp x hm]),
    fun y hy => mul_left_cancel₀ (pow_ne_zero h (unit_ne (hx.unit x hm)))
      ((hp y hy).trans (hp x hm).symm)⟩

theorem anchor (hx : Solution X (slice h T (b*b))) :
    ∃ c, (c=b ∨ c= -b) ∧ ∀ x∈X, x^h=c :=
  anchor_for hx fun _ h => (in_slice.mp h).2

/-- The product target itself is assembled from the quotient and the
exceptional slice. -/
theorem Split.assembled_target (s : Split A T h b) (f : Solution A T) :
    Critical.assemble h (proj h T) (b*b) (slice h T (b*b))=T := by
  have hr : A=Critical.assemble h (proj h A) b (slice h A b) := s.recover
  have hp := assemble_products s.low.pos s.outer.unit s.alone (in_fibre s.alone.1)
    (show ∀ x∈slice h A b, x^h=b from fun _ h => (in_slice.mp h).2)
  rw [←hr,f.labels,s.outer.labels,s.inner.labels] at hp
  exact hp.symm

/-- The two solutions and their aligned anchor recover a split with the
original target. In particular both pieces can be read back literally. -/
theorem Split.assemble (s : Split A T h b) (f : Solution A T)
    (hy : Solution Y (proj h T)) (ha : Alone Y c) (hs : c*c=b*b)
    (hx : Solution X (slice h T (b*b))) (hc : ∀ x∈X, x^h=c) :
    Solution (Critical.assemble h Y c X) T ∧
      Split (Critical.assemble h Y c X) T h c ∧
      proj h (Critical.assemble h Y c X)=Y ∧
      slice h (Critical.assemble h Y c X) c=X := by
  have hh := s.low.pos
  have hne : X.Nonempty := card_pos.mp (by have := hx.width;omega)
  have hp := assemble_proj hh hy.unit ha.1 hne hc
  have hi := assemble_slice (Y:=Y) hh hc
  have hcard := assemble_card hh hy.unit ha.1 hc
  have hz := assemble_solution hh hy ha hx hc
  rw [hs,s.assembled_target f] at hz
  have hout : Y.card=(proj h A).card := by
    have := hy.width
    have := s.outer.width
    omega
  have hin : X.card=(slice h A b).card := by
    have := hx.width
    have := s.inner.width
    omega
  have he : (Critical.assemble h Y c X).card=A.card :=
    hcard.trans (by rw [hout,hin,←s.size])
  refine ⟨hz,⟨⟨hh,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,hp,hi⟩
  · rw [hp,hout]
    exact s.low.many
  · rw [hp,hout,he]
    exact s.low.cost
  · rw [hi,hin]
    exact s.small
  · rw [hp]
    exact ha
  · rw [hp]
    exact hy
  · rw [hi,hs]
    exact hx
  · rw [hs]
    exact s.rigid
  · rw [hp,hi]
    exact hcard
  rw [hp,hi]
  rfl

end Directions.Bands.Critical
