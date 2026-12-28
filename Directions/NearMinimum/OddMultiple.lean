module

public import Directions.NearMinimum.ManyQuarter

/-!
# Odd configurations at the boundary 2n-4

With relatively few interior points, an off-centre model of odd size
is a regular even polygon with one pole, or that polygon with opposite
poles and one vertex removed. The latter loses zero or one interior point.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord

variable {Q P V : Finset ℂ} {p : ℂ} {h C : ℕ}

theorem Outlying.odd_models (ho : Outlying Q p h) (hg : General Q)
    (hn : 10^6 ≤ Q.card) (hod : Odd Q.card) (hm : (lines Q).card+4 ≤ 2*Q.card)
    (hk : 4*(innerPoints Q).card+37 < Q.card) :
    Even h ∧ Solo.Valid h p ∧
      (Q = Solo.config h p ∨ ∃ t ∈ roots h, Q = (Twin.config h p).erase t) := by
  rw [card_lines] at hm
  let A := onCircle Q
  have hs : A ⊆ Q := filter_subset ..
  have hsize : Q.card ≤ A.card+3 := ho.size_zero
  have hlarge : 55 ≤ A.card := by omega
  have hN : 40 < h := by have : A.card ≤ h := ho.regular.size ho.pos; omega
  have hz : 0 ∉ Q := by
    intro h
    have m := Filling.centre_many hg ho.mem h ho.nz ho.off hs ho.pos ho.regular ho.size hlarge
    omega
  have hb : Q.card ≤ A.card+2 := ho.size_nonzero hz
  have hall : ∀ x ∈ Q, x ∈ A ∨ x = p ∨ x = -p := by
    intro x hx
    by_cases he : x ∈ A
    · exact Or.inl he
    have h := ho.other (mem_sdiff.mpr ⟨hx,he⟩)
    simp only [mem_insert,mem_singleton] at h
    exact Or.inr (h.resolve_left (fun e => hz (e ▸ hx)))
  have hpos : p ∉ A := fun h => ho.off (onCircle_unit Q p h)
  have hpl := card_le_card (insert_subset ho.mem hs)
  rw [card_insert_of_notMem hpos] at hpl
  have hf (B : Finset ℂ) (hB : B.card+1 = Q.card) (hG : General (insert p B))
      (hsub : B ⊆ Q ∨ -p ∈ Q) (hm' : (B \ Q).card ≤ 1)
      (hS : Saturated B p h) : B = roots h ∧ Even h ∧ Solo.Valid h p := by
    have he : Even B.card := by rw [Nat.odd_iff] at hod;rw [Nat.even_iff];omega
    have hle := card_le_card hS.sub
    rw [card_roots ho.pos] at hle
    have heq := hS.full_many ho.mem hg (by omega) hsub hm' (by omega) he
    have hc := hS.contacts
    rw [heq] at hG he hc
    rw [card_roots ho.pos] at he
    exact ⟨heq,he,by exact ⟨by omega,ho.off,hG,hc⟩⟩
  by_cases hopp : -p ∈ Q
  · have he : Even h := by
      by_contra h
      have := Filling.odd_many hg ho.mem hopp ho.nz ho.off hs
        (Nat.not_even_iff_odd.mp h) ho.regular ho.size hlarge
      omega
    have hn' : -p ∉ insert p A := by
      rw [mem_insert]
      exact not_or.mpr ⟨fun e => ho.nz (neg_eq_self.mp e),fun h =>
        ho.off (by rw [← norm_neg]; exact onCircle_unit Q _ h)⟩
    have hlow := card_le_card (insert_subset hopp (insert_subset ho.mem hs))
    rw [card_insert_of_notMem hn',card_insert_of_notMem hpos] at hlow
    have hne : ∃ x ∈ A, -x ∉ A := by
      apply odd_asymmetric
      · rw [Nat.odd_iff] at hod ⊢
        omega
      exact fun h => hz (hs h)
    obtain ⟨x,hx,hneg,hr',hG,hc⟩ := Filling.asym_restore hg ho.mem hopp ho.nz ho.off
      hs ho.pos he ho.regular hne
    have hcount := card_insert_of_notMem hx
    have hsat := Chord.saturated hG (subset_insert ..) (mem_insert_self ..)
      ho.off ho.pos hr' (by have := card_le_card hc; omega)
    have hh : (insert x A \ Q).card ≤ 1 := by
      have ht : insert x A \ Q ⊆ {x} := by
        intro y hy
        obtain ⟨hy,hny⟩ := mem_sdiff.mp hy
        exact mem_singleton.mpr ((mem_insert.mp hy).resolve_right (fun he => hny (hs he)))
      exact (card_le_card ht).trans (card_singleton _).le
    obtain ⟨hfull,he',v⟩ := hf _ (by omega) hG (Or.inr hopp) hh hsat
    have hx' : x ∈ roots h := hfull ▸ mem_insert_self x A
    have hxp : p ≠ x := fun e => v.not_mem (e.symm ▸ hx')
    have hxn : -p ≠ x := fun e => ho.off (by rw [← norm_neg,e,roots_unit ho.pos hx'])
    refine ⟨he',v,Or.inr ⟨x,hx',?_⟩⟩
    rw [Twin.config,erase_insert_of_ne hxn,erase_insert_of_ne hxp,←hfull,erase_insert hx]
    apply Subset.antisymm _ (insert_subset hopp (insert_subset ho.mem hs))
    intro y hy
    simp only [mem_insert]
    rcases hall y hy with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  have heq : Q = insert p A := by
    apply Subset.antisymm _ (insert_subset ho.mem hs)
    intro y hy
    rcases hall y hy with h|e|e
    · exact mem_insert_of_mem h
    · exact mem_insert.mpr (Or.inl e)
    · exact (hopp (e ▸ hy)).elim
  have hhi := congrArg Finset.card heq
  rw [card_insert_of_notMem hpos] at hhi
  have hsat := Chord.saturated hg hs ho.mem ho.off ho.pos ho.regular (by omega)
  have hcard : (A \ Q).card ≤ 1 := by rw [sdiff_eq_empty_iff_subset.mpr hs,card_empty];omega
  obtain ⟨hfull,he,v⟩ := hf A hhi.symm (hg.mono (insert_subset ho.mem hs)) (Or.inl hs) hcard hsat
  exact ⟨he,v,Or.inl (by rw [heq,hfull];rfl)⟩

theorem Alternatives.odd_off (ha : Alternatives Q) (hg : General Q)
    (hn : 10^6 ≤ Q.card) (hod : Odd Q.card) (hm : (lines Q).card+4 ≤ 2*Q.card)
    (hi : 2 ≤ (innerPoints Q).card) : ∃ p h, Outlying Q p h := by
  rcases ha with hd|hp|hh|ho
  · have hE : EllipseOrCentre Q := ⟨AffineEquiv.refl ℝ ℂ, fun _ hx => hd _ hx⟩
    have := inner_at_most_one hE
    omega
  · rw [card_lines] at hm
    have := para_lower hp
    omega
  · rw [card_lines] at hm
    by_cases hz : 0 ∈ Q
    · have hc := card_erase_of_mem hz
      have ht : ∀ x ∈ Q.erase 0, Hyp x := fun x hx =>
        (hh x (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      have := hyperbola_with_centre hg hz (erase_subset ..) ht (by omega)
      omega
    have hc := (hyper_extremal (A := Q) (fun t ht => (hh _ ht).resolve_left
      (fun e => hz (e ▸ ht)))).2 hm
    exact ((Nat.not_even_iff_odd.mpr hod) hc.1).elim
  exact ho

theorem odd_multiple_models (hn : 10^15 ≤ P.card) (hg : General P) (hod : Odd P.card)
    (hm : (lines P).card+4 ≤ 2*P.card) (hi : 2 ≤ (innerPoints P).card)
    (hk : 4*(innerPoints P).card+37 < P.card) :
    ∃ (F : PlaneMap) (h : ℕ) (p : ℂ), Even h ∧ Solo.Valid h p ∧
      (P.image F = Solo.config h p ∨ ∃ t ∈ roots h, P.image F = (Twin.config h p).erase t) := by
  obtain ⟨V,hs,hv,ha⟩ := half_convex hg (by omega) (by omega)
  obtain ⟨F,hF⟩ := alternatives (by decide) (seven_two.trans hn) hg (by omega) hs hv ha
  have h₁ := card_image_of_injective P F.injective
  have h₂ := card_inner_image F P
  have h₃ := card_lines_affine F P
  have hG := hg.image_affine F
  have hn' : 10^6 ≤ (P.image F).card := by omega
  have ho : Odd (P.image F).card := by rwa [h₁]
  obtain ⟨p,h,hp⟩ := hF.odd_off hG hn' ho (by omega) (by omega)
  exact ⟨F,h,p,hp.odd_models hG hn' ho (by omega) (by omega)⟩

theorem odd_multiple_residue (hn : 10^15 ≤ P.card) (hg : General P) (hod : Odd P.card)
    (hm : (lines P).card+4 ≤ 2*P.card) (hi : 2 ≤ (innerPoints P).card)
    (hk : 4*(innerPoints P).card+37 < P.card) :
    (innerPoints P).card%4 ≠ 1 := by
  obtain ⟨F,h,p,he,v,hm'⟩ := odd_multiple_models hn hg hod hm hi hk
  rw [←card_inner_image F]
  rcases hm' with e|⟨t,ht,e⟩
  · rw [e]
    have := Nat.even_iff.mp (v.even_inner he)
    omega
  have w := v.both he
  have h₄ := w.four_dvd
  rw [e,w.erase_eq ht]
  by_cases hh : t ∈ innerPoints (Twin.config h p)
  · rw [card_erase_of_mem hh]
    omega
  rw [erase_eq_of_notMem hh]
  omega

end Directions
