module

public import Addenda.Configurations.OrderBase

/-!
# A jump of precisely six directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

theorem Base.branch_norm (b : Base h p q) (hu : u^h = 1) (hy : y ∈ branch h p q u) :
    ‖p+q*u‖ = 1 := by
  obtain ⟨hy,_,ht⟩ := b.mem_branch.mp hy
  have he := congrArg (fun a : ℂ => ‖a‖) ht.symm
  simpa only [target,norm_mul,norm_neg,pow_unit b.pos hu,one_mul,norm_pow,
    pow_unit b.triple hy,one_pow] using he

theorem Base.branch_conj (b : Base h p q) (hy : y ∈ branch h p q u) :
    conj y ∈ branch h p q (conj u) := by
  obtain ⟨hy,hn,ht⟩ := b.mem_branch.mp hy
  refine b.mem_branch.mpr ⟨conjugate hy,fun he => hn ?_,?_⟩
  · simpa only [conj_conj] using conjugate he
  rw [←map_pow,ht,target,map_mul,map_neg,map_add,map_mul,b.realL,b.realR,target]

theorem Base.not_real (b : Base h p q) (hy : y ∈ branch h p q u) : conj u ≠ u := by
  intro he
  have ht := (b.mem_branch.mp hy).2.2
  have hc := (b.mem_branch.mp (b.branch_conj hy)).2.2
  rw [he,←ht,←map_pow] at hc
  have hu := pow_unit b.triple (b.mem_branch.mp hy).1
  have hr := even_pow (show ‖y^3‖ = 1 by rw [norm_pow,hu,one_pow]) hc (dvd_refl 2)
  apply (b.mem_branch.mp hy).2.1
  obtain ⟨k,hk⟩ := b.div6
  rw [hk,show 6 = 3*2 by rfl,pow_mul,pow_mul,hr,one_pow]

theorem Base.choice (b : Base h p q) (hu : u^h = 1) (hv : v^h = 1)
    (hy : y ∈ branch h p q u) (hx : x ∈ branch h p q v) : v = u ∨ v = conj u := by
  exact unit_choice b.realL b.realR b.left b.right (pow_unit b.pos hv) (pow_unit b.pos hu)
    (b.branch_norm hv hx) (b.branch_norm hu hy)

theorem Base.disjoint (b : Base h p q) (hu : u^h = 1) (hv : v^h = 1)
    (hn : u ≠ v) : Disjoint (output h p q u) (output h p q v) := by
  rw [Finset.disjoint_left]
  intro d hd he
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  obtain ⟨t,ht,h⟩ := mem_image.mp he
  have h₁ := b.mem_branch.mp hs
  have h₂ := b.mem_branch.mp ht
  obtain rfl := b.swap.unique h₂.1 h₁.1 h₂.2.1 h
  obtain ⟨x,hx,hx',hxu,hxq⟩ := b.lift hu hs
  obtain ⟨y,hy,_,hyv,hyq⟩ := b.lift hv ht
  obtain rfl := b.unique hx hy hx' (hxq.trans hyq.symm)
  exact hn (hxu.symm.trans hyv)

theorem Base.branch_layer (b : Base h p q) (hy : y ∈ branch h p q u) :
    branch h p q u = layer 3 y := by
  obtain ⟨hy,hn,ht⟩ := b.mem_branch.mp hy
  ext t
  rw [b.mem_branch,mem_layer (by decide) (unit_ne (pow_unit b.triple hy))]
  refine ⟨fun h => h.2.2.trans ht.symm,fun he => ⟨?_,?_,he.trans ht⟩⟩
  · rw [pow_mul,he,←pow_mul,hy]
  intro hv
  apply hn
  obtain ⟨k,hk⟩ := dvd_trans (by decide : 3 ∣ 6) b.div6
  rw [hk,pow_mul,←he,←pow_mul,←hk,hv]

theorem Base.card_output (b : Base h p q) (hy : y ∈ branch h p q u) :
    (output h p q u).card = 3 := by
  have hi : Set.InjOn (fan q) ↑(branch h p q u) := by
    intro s hs t ht he
    have h := b.mem_branch.mp hs
    exact b.swap.unique h.1 (b.mem_branch.mp ht).1 h.2.1 he
  rw [output,card_image_of_injOn hi,b.branch_layer hy,
    card_layer (by decide) (unit_ne (pow_unit b.triple (b.mem_branch.mp hy).1))]


theorem Base.decompose (b : Base h p q) (hu : u^h = 1) (hy : y ∈ branch h p q u) :
    extra h p q = output h p q u ∪ output h p q (conj u) := by
  ext d
  rw [b.mem_extra,mem_union]
  constructor
  · rintro ⟨v,hv,hd⟩
    obtain ⟨x,hx,_⟩ := mem_image.mp hd
    rcases b.choice hu hv hy hx with rfl|rfl
    · exact Or.inl hd
    exact Or.inr hd
  rintro (hd|hd)
  · exact ⟨u,hu,hd⟩
  exact ⟨conj u,conjugate hu,hd⟩

theorem Base.six (b : Base h p q) (hu : u^h = 1) (hy : y ∈ branch h p q u) :
    (extra h p q).card = 6 := by
  rw [b.decompose hu hy,card_union_of_disjoint
    (b.disjoint hu (conjugate hu) (Ne.symm (b.not_real hy))),
    b.card_output hy,b.card_output (b.branch_conj hy)]

theorem Base.jump (b : Base h p q) :
    (extra h p q).card = 0 ∨ (extra h p q).card = 6 := by
  rcases (extra h p q).eq_empty_or_nonempty with he|⟨d,hd⟩
  · exact Or.inl (by rw [he,card_empty])
  obtain ⟨u,hu,hu'⟩ := b.mem_extra.mp hd
  obtain ⟨y,hy,_⟩ := mem_image.mp hu'
  exact Or.inr (b.six hu hy)

theorem Base.mono (b : Base h p q) : common h p q ⊆ common (3*h) p q := by
  have hs : roots h ⊆ roots (3*h) := fun _ ht => (mem_roots b.triple).mpr
    (triple_pow ((mem_roots b.pos).mp ht))
  exact inter_subset_inter (image_mono _ hs) (image_mono _ hs)

theorem Base.count (b : Base h p q) :
    (wheel 1 p ∩ wheel 1 q).ncard = (common h p q).card + (extra h p q).card := by
  rw [b.wheels.2,extra,card_sdiff_of_subset b.mono,Nat.add_sub_of_le (card_le_card b.mono)]


/-- A test just on the base polygon. -/
def gate (h : ℕ) (p q : ℂ) : Prop :=
  ∃ u : ℂ, u^h = 1 ∧ (target p q u)^h = 1 ∧ (target p q u)^(h/3) ≠ 1

theorem Base.test (b : Base h p q) : (extra h p q).card = 6 ↔ gate h p q := by
  have hd : 3 ∣ h := dvd_trans (by decide : 3 ∣ 6) b.div6
  constructor
  · intro hc
    obtain ⟨d,hd'⟩ := card_pos.mp (show 0 < (extra h p q).card by omega)
    obtain ⟨u,hu,hw⟩ := b.mem_extra.mp hd'
    obtain ⟨y,hy,_⟩ := mem_image.mp hw
    obtain ⟨hh,hn,ht⟩ := b.mem_branch.mp hy
    refine ⟨u,hu,?_,?_⟩
    · rw [←ht,←pow_mul,hh]
    rw [←ht,←pow_mul,Nat.mul_div_cancel' hd]
    exact hn
  rintro ⟨u,hu,hv,hn⟩
  let _ : NeZero h := ⟨b.pos.ne'⟩
  have hg := (Apex.edge_root b.triple).pow b.triple (show 3*h = 3*h by rfl)
  obtain ⟨i,_,hi⟩ := hg.eq_pow_of_pow_eq_one hv
  have hy : (Apex.edge (3*h)^i)^3 = target p q u := by rw [pow_right_comm];exact hi
  apply b.six hu (y := Apex.edge (3*h)^i)
  rw [b.mem_branch,pow_mul,hy]
  refine ⟨hv,?_,rfl⟩
  rw [←hy,←pow_mul,Nat.mul_div_cancel' hd] at hn
  exact hn

theorem Base.gate (b : Base h p q) :
    (wheel 1 p ∩ wheel 1 q).ncard = (common h p q).card + 6 ↔ Conductor.gate h p q := by
  rw [b.count,Nat.add_left_cancel_iff,b.test]

end Conductor

end Directions
