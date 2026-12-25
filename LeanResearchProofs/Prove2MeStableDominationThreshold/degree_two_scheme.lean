/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeStableDominationThreshold.Defs

/-!
Proof of `Prove2MeStableDominationThreshold.degree_two_scheme`, as the harness's prover wrote it; the final theorem is renamed
`Prove2MeStableDominationThreshold.degree_two_scheme_proof`.
-/

public section

open Prove2MeStableDominationThreshold

open scoped BigOperators

section
theorem Prove2MeStableDominationThreshold.prev_bounded {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (h : BoundedDegree G 2) : BoundedDegree (previous G) 2 := by
  intro v
  have hsub : (fun x : Fin n => Fin.castSucc x) '' ((previous G).neighborSet v) ⊆ G.neighborSet v.castSucc := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [previous, SimpleGraph.mem_neighborSet] using hx
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at h1
  exact h1.trans (h _)

theorem Prove2MeStableDominationThreshold.path_dom {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (l : List V), List.IsChain G.Adj l →
      ∃ D : Finset V, D ⊆ l.toFinset ∧ D.card ≤ (l.length + 2) / 3 ∧
        ∀ x ∈ l, x ∈ D ∨ ∃ u ∈ D, G.Adj x u := by
  intro l
  match l with
  | [] => intro _; exact ⟨∅, by simp⟩
  | [a] => intro _; exact ⟨{a}, by simp⟩
  | [a, b] =>
    intro h
    rw [List.isChain_cons_cons] at h
    refine ⟨{a}, by simp, by simp, ?_⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · simp
    · right; exact ⟨a, by simp, h.1.symm⟩
  | a :: b :: c :: t =>
    intro h
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at h
    obtain ⟨hab, hbc, ht⟩ := h
    have ht' : List.IsChain G.Adj t := ht.tail
    obtain ⟨D, hD1, hD2, hD3⟩ := path_dom G t ht'
    refine ⟨insert b D, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp
      · have := hD1 hx
        simp at this ⊢
        tauto
    · calc (insert b D).card ≤ D.card + 1 := Finset.card_insert_le _ _
        _ ≤ (t.length + 2) / 3 + 1 := by omega
        _ = ((a :: b :: c :: t).length + 2) / 3 := by simp; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · right; exact ⟨b, by simp, hab⟩
      · left; simp
      · right; exact ⟨b, by simp, hbc.symm⟩
      · rcases hD3 x hx with h1 | ⟨u, hu, hu2⟩
        · left; exact Finset.mem_insert_of_mem h1
        · right; exact ⟨u, Finset.mem_insert_of_mem hu, hu2⟩

theorem Prove2MeStableDominationThreshold.nbr_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : BoundedDegree G 2) (u : Fin n) :
    (Finset.univ.filter (fun y => G.Adj u y)).card ≤ 2 := by
  have := h u
  rw [← Set.ncard_coe_finset]
  convert this using 2
  ext y; simp [SimpleGraph.mem_neighborSet]

theorem Prove2MeStableDominationThreshold.lower_part {n : ℕ} (G : SimpleGraph (Fin n))
    (h : BoundedDegree G 2) (D P : Finset (Fin n)) (hD : Dominates G D)
    (hP : ∀ x ∈ P, ∀ y, G.Adj x y → y ∈ P) : P.card ≤ 3 * (D ∩ P).card := by
  classical
  have hsub : P ⊆ (D ∩ P).biUnion (fun u => insert u (Finset.univ.filter (fun y => G.Adj u y))) := by
    intro x hx
    rcases hD x with h1 | ⟨u, hu, hxu⟩
    · simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨x, ⟨h1, hx⟩, Or.inl rfl⟩
    · simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨u, ⟨hu, hP x hx u hxu⟩, Or.inr hxu.symm⟩
  calc P.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ D ∩ P, (insert u (Finset.univ.filter (fun y => G.Adj u y))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ u ∈ D ∩ P, 3 := by
        apply Finset.sum_le_sum
        intro u _
        have := nbr_card G h u
        have := Finset.card_insert_le u (Finset.univ.filter (fun y => G.Adj u y))
        omega
    _ = 3 * (D ∩ P).card := by simp [mul_comm]

def Prove2MeStableDominationThreshold.pd {V : Type*} [DecidableEq V] : List V → Finset V
  | [] => ∅
  | [a] => {a}
  | [a, _] => {a}
  | _ :: b :: _ :: t => insert b (pd t)

theorem Prove2MeStableDominationThreshold.pd_spec {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (l : List V), List.IsChain G.Adj l →
      pd l ⊆ l.toFinset ∧ (pd l).card ≤ (l.length + 2) / 3 ∧
        ∀ x ∈ l, x ∈ pd l ∨ ∃ u ∈ pd l, G.Adj x u := by
  intro l
  match l with
  | [] => intro _; simp [pd]
  | [a] => intro _; simp [pd]
  | [a, b] =>
    intro h
    rw [List.isChain_cons_cons] at h
    refine ⟨by simp [pd], by simp [pd], ?_⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · simp [pd]
    · right; exact ⟨a, by simp [pd], h.1.symm⟩
  | a :: b :: c :: t =>
    intro h
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at h
    obtain ⟨hab, hbc, ht⟩ := h
    have ht' : List.IsChain G.Adj t := ht.tail
    obtain ⟨hD1, hD2, hD3⟩ := pd_spec G t ht'
    simp only [pd]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp
      · have := hD1 hx
        simp at this ⊢
        tauto
    · calc (insert b (pd t)).card ≤ (pd t).card + 1 := Finset.card_insert_le _ _
        _ ≤ (t.length + 2) / 3 + 1 := by omega
        _ = ((a :: b :: c :: t).length + 2) / 3 := by simp; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · right; exact ⟨b, by simp, hab⟩
      · left; simp
      · right; exact ⟨b, by simp, hbc.symm⟩
      · rcases hD3 x hx with h1 | ⟨u, hu, hu2⟩
        · left; exact Finset.mem_insert_of_mem h1
        · right; exact ⟨u, Finset.mem_insert_of_mem hu, hu2⟩

theorem Prove2MeStableDominationThreshold.pd_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) : ∀ l : List V, pd (l.map f) = (pd l).map f
  | [] => by simp [pd]
  | [a] => by simp [pd]
  | [a, b] => by simp [pd]
  | a :: b :: c :: t => by simp [pd, pd_map f t]

theorem Prove2MeStableDominationThreshold.pd_card {V : Type*} [DecidableEq V] :
    ∀ l : List V, (pd l).card ≤ l.length
  | [] => by simp [pd]
  | [a] => by simp [pd]
  | [a, b] => by simp [pd]
  | a :: b :: c :: t => by
    simp only [pd, List.length_cons]
    have := pd_card t
    have := Finset.card_insert_le b (pd t)
    omega

theorem Prove2MeStableDominationThreshold.dD {V : Type*} [DecidableEq V] (X Y : Finset (List V)) :
    (X.biUnion pd \ Y.biUnion pd).card ≤ ∑ s ∈ X \ Y, s.length := by
  have : X.biUnion pd \ Y.biUnion pd ⊆ (X \ Y).biUnion pd := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_biUnion] at hx ⊢
    obtain ⟨⟨s, hs, hxs⟩, h2⟩ := hx
    exact ⟨s, ⟨hs, fun hY => h2 ⟨s, hY, hxs⟩⟩, hxs⟩
  exact (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun s _ => pd_card s))

theorem Prove2MeStableDominationThreshold.opt_attained {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ D : Finset (Fin n), Dominates G D ∧ D.card = optimum G := by
  have hne : {k : ℕ | ∃ D : Finset (Fin n), Dominates G D ∧ D.card = k}.Nonempty :=
    ⟨_, Finset.univ, fun v => Or.inl (Finset.mem_univ v), rfl⟩
  exact Nat.sInf_mem hne

noncomputable def Prove2MeStableDominationThreshold.segOf {V : Type*}
    (segs : Finset (List V)) (x : V) : List V := by
  classical
  exact if h : ∃ s ∈ segs, x ∈ s then h.choose else [x]

def Prove2MeStableDominationThreshold.toEnd {V : Type*} [DecidableEq V] (s : List V) (x : V) :
    List V := if s.getLast? = some x then s else s.reverse

def Prove2MeStableDominationThreshold.toStart {V : Type*} [DecidableEq V] (s : List V) (y : V) :
    List V := if s.head? = some y then s else s.reverse

def Prove2MeStableDominationThreshold.splitSeg {V : Type*} [DecidableEq V] (L : ℕ) (s : List V) :
    Finset (List V) :=
  if 2 * L < s.length then {s.take (s.length / 2), s.drop (s.length / 2)} else {s}

noncomputable def Prove2MeStableDominationThreshold.join {V : Type*} [DecidableEq V] (L : ℕ)
    (segs : Finset (List V)) (x y : V) : Finset (List V) :=
  if segOf segs x = segOf segs y ∨ (L ≤ (segOf segs x).length ∧ L ≤ (segOf segs y).length) then segs
  else ((segs.erase (segOf segs x)).erase (segOf segs y)) ∪
    splitSeg L (toEnd (segOf segs x) x ++ toStart (segOf segs y) y)

def Prove2MeStableDominationThreshold.liftSegs {n : ℕ} (segs : Finset (List (Fin n))) :
    Finset (List (Fin (n+1))) :=
  segs.map ⟨List.map Fin.castSucc, List.map_injective_iff.2 (Fin.castSucc_injective n)⟩

noncomputable def Prove2MeStableDominationThreshold.St (L : ℕ) :
    (n : ℕ) → SimpleGraph (Fin n) → Finset (List (Fin n))
  | 0, _ => ∅
  | n+1, G => by
    classical
    exact (Finset.univ.filter (fun u => G.Adj (Fin.last n) u)).toList.foldl
      (fun acc u => join L acc (Fin.last n) u)
      (insert [Fin.last n] (liftSegs (St L n (previous G))))

noncomputable def Prove2MeStableDominationThreshold.Sgy (L : ℕ) : Strategy :=
  fun n G => (St L n G).biUnion pd

theorem Prove2MeStableDominationThreshold.dist_tri {V : Type*} [DecidableEq V] (A B C : Finset V) :
    (A \ C).card + (C \ A).card ≤ ((A \ B).card + (B \ A).card) + ((B \ C).card + (C \ B).card) := by
  have h1 : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have h2 : C \ A ⊆ (C \ B) ∪ (B \ A) := by
    intro x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  omega

theorem Prove2MeStableDominationThreshold.segOf_spec {V : Type*} (segs : Finset (List V)) (x : V) :
    (segOf segs x ∈ segs ∧ x ∈ segOf segs x) ∨ segOf segs x = [x] := by
  classical
  unfold segOf
  split_ifs with h
  · left; convert h.choose_spec using 2
  · right; rfl

theorem Prove2MeStableDominationThreshold.segOf_len {V : Type*} (L : ℕ) (hL : 1 ≤ L)
    (segs : Finset (List V)) (x : V) (hlen : ∀ s ∈ segs, s.length ≤ 2 * L) :
    (segOf segs x).length ≤ 2 * L := by
  rcases segOf_spec segs x with ⟨h, _⟩ | h
  · exact hlen _ h
  · rw [h]; simp; omega

theorem Prove2MeStableDominationThreshold.splitSeg_sum {V : Type*} [DecidableEq V] (L : ℕ)
    (s : List V) : ∑ t ∈ splitSeg L s, t.length ≤ s.length := by
  unfold splitSeg
  split_ifs with h
  · by_cases hab : s.take (s.length / 2) = s.drop (s.length / 2)
    · rw [hab]; simp
    · rw [Finset.sum_pair hab]; simp; omega
  · simp

theorem Prove2MeStableDominationThreshold.splitSeg_len {V : Type*} [DecidableEq V] (L : ℕ)
    (s : List V) (hs : s.length ≤ 3 * L) : ∀ t ∈ splitSeg L s, t.length ≤ 2 * L := by
  unfold splitSeg
  split_ifs with h
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp <;> omega
  · intro t ht; simp at ht; subst ht; omega

theorem Prove2MeStableDominationThreshold.toEnd_len {V : Type*} [DecidableEq V] (s : List V) (x : V) :
    (toEnd s x).length = s.length := by
  unfold toEnd; split_ifs <;> simp

theorem Prove2MeStableDominationThreshold.toStart_len {V : Type*} [DecidableEq V] (s : List V) (x : V) :
    (toStart s x).length = s.length := by
  unfold toStart; split_ifs <;> simp

theorem Prove2MeStableDominationThreshold.join_len {V : Type*} [DecidableEq V] (L : ℕ) (hL : 1 ≤ L)
    (segs : Finset (List V)) (x y : V) (hlen : ∀ s ∈ segs, s.length ≤ 2 * L) :
    ∀ s ∈ join L segs x y, s.length ≤ 2 * L := by
  unfold join
  split_ifs with h
  · exact hlen
  · intro s hs
    rw [Finset.mem_union] at hs
    rcases hs with hs | hs
    · exact hlen s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
    · refine splitSeg_len L _ ?_ s hs
      have := segOf_len L hL segs x hlen
      have := segOf_len L hL segs y hlen
      simp only [List.length_append, toEnd_len, toStart_len]
      omega

theorem Prove2MeStableDominationThreshold.join_dist {V : Type*} [DecidableEq V] (L : ℕ) (hL : 1 ≤ L)
    (segs : Finset (List V)) (x y : V) (hlen : ∀ s ∈ segs, s.length ≤ 2 * L) :
    (segs.biUnion pd \ (join L segs x y).biUnion pd).card +
      ((join L segs x y).biUnion pd \ segs.biUnion pd).card ≤ 8 * L := by
  have hx := segOf_len L hL segs x hlen
  have hy := segOf_len L hL segs y hlen
  have e1 := dD segs (join L segs x y)
  have e2 := dD (join L segs x y) segs
  have s1 : ∑ s ∈ segs \ join L segs x y, s.length ≤ 4 * L := by
    have hsub : segs \ join L segs x y ⊆ {segOf segs x, segOf segs y} := by
      intro s hs
      unfold join at hs
      split_ifs at hs with h
      · simp at hs
      · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, not_or, not_and] at hs
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hc
        push_neg at hc
        exact hs.2.1 hc.2 hc.1 hs.1
    calc _ ≤ ∑ s ∈ ({segOf segs x, segOf segs y} : Finset (List V)), s.length :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ (segOf segs x).length + (segOf segs y).length := by
          by_cases hab : segOf segs x = segOf segs y
          · rw [hab]; simp
          · rw [Finset.sum_pair hab]
      _ ≤ 4 * L := by omega
  have s2 : ∑ s ∈ join L segs x y \ segs, s.length ≤ 4 * L := by
    unfold join
    split_ifs with h
    · simp
    · calc _ ≤ ∑ s ∈ splitSeg L (toEnd (segOf segs x) x ++ toStart (segOf segs y) y), s.length := by
            apply Finset.sum_le_sum_of_subset
            intro s hs
            simp only [Finset.mem_sdiff, Finset.mem_union] at hs
            rcases hs.1 with h1 | h1
            · exact absurd (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1)) hs.2
            · exact h1
        _ ≤ _ := splitSeg_sum L _
        _ ≤ 4 * L := by simp only [List.length_append, toEnd_len, toStart_len]; omega
  omega

theorem Prove2MeStableDominationThreshold.endpoint {V : Type*} (H : SimpleGraph V) (s : List V)
    (hc : List.IsChain H.Adj s) (hn : s.Nodup) (x : V) (hx : x ∈ s)
    (hdeg : ∀ a b, H.Adj x a → H.Adj x b → a = b) :
    s.head? = some x ∨ s.getLast? = some x := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx
  rcases l1.eq_nil_or_concat with h1 | ⟨l1', a, rfl⟩
  · subst h1; left; simp
  rcases l2 with _ | ⟨b, l2'⟩
  · right; simp
  exfalso
  have hc' : List.IsChain H.Adj (l1' ++ [a] ++ [x] ++ b :: l2') := by simpa using hc
  rw [List.isChain_append] at hc'
  obtain ⟨hc1, _, hxb'⟩ := hc'
  rw [List.isChain_append] at hc1
  obtain ⟨_, _, hax⟩ := hc1
  have hax' : H.Adj a x := hax a (by simp) x (by simp)
  have hxb : H.Adj x b := hxb' x (by simp) b (by simp)
  have hab := hdeg a b hax'.symm hxb
  subst hab
  have : (l1' ++ [a] ++ x :: a :: l2').Nodup := by simpa using hn
  simp [List.nodup_append] at this

theorem Prove2MeStableDominationThreshold.toEnd_chain {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (s : List V) (x : V) (hc : List.IsChain H.Adj s) : List.IsChain H.Adj (toEnd s x) := by
  unfold toEnd; split_ifs
  · exact hc
  · rw [List.isChain_reverse]; exact hc.imp (fun a b h => h.symm)

theorem Prove2MeStableDominationThreshold.toStart_chain {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (s : List V) (x : V) (hc : List.IsChain H.Adj s) : List.IsChain H.Adj (toStart s x) := by
  unfold toStart; split_ifs
  · exact hc
  · rw [List.isChain_reverse]; exact hc.imp (fun a b h => h.symm)

theorem Prove2MeStableDominationThreshold.toEnd_mem {V : Type*} [DecidableEq V] (s : List V) (x a : V) :
    a ∈ toEnd s x ↔ a ∈ s := by
  unfold toEnd; split_ifs <;> simp

theorem Prove2MeStableDominationThreshold.toStart_mem {V : Type*} [DecidableEq V] (s : List V) (x a : V) :
    a ∈ toStart s x ↔ a ∈ s := by
  unfold toStart; split_ifs <;> simp

theorem Prove2MeStableDominationThreshold.toEnd_nodup {V : Type*} [DecidableEq V] (s : List V) (x : V)
    (h : s.Nodup) : (toEnd s x).Nodup := by
  unfold toEnd; split_ifs
  · exact h
  · exact List.nodup_reverse.2 h

theorem Prove2MeStableDominationThreshold.toStart_nodup {V : Type*} [DecidableEq V] (s : List V) (x : V)
    (h : s.Nodup) : (toStart s x).Nodup := by
  unfold toStart; split_ifs
  · exact h
  · exact List.nodup_reverse.2 h

theorem Prove2MeStableDominationThreshold.toEnd_last {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (s : List V) (hc : List.IsChain H.Adj s) (hn : s.Nodup) (x : V) (hx : x ∈ s)
    (hdeg : ∀ a b, H.Adj x a → H.Adj x b → a = b) : (toEnd s x).getLast? = some x := by
  unfold toEnd; split_ifs with h
  · exact h
  · rcases endpoint H s hc hn x hx hdeg with h1 | h1
    · rw [List.getLast?_reverse]; exact h1
    · exact absurd h1 h

theorem Prove2MeStableDominationThreshold.toStart_head {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (s : List V) (hc : List.IsChain H.Adj s) (hn : s.Nodup) (x : V) (hx : x ∈ s)
    (hdeg : ∀ a b, H.Adj x a → H.Adj x b → a = b) : (toStart s x).head? = some x := by
  unfold toStart; split_ifs with h
  · exact h
  · rcases endpoint H s hc hn x hx hdeg with h1 | h1
    · exact absurd h1 h
    · rw [List.head?_reverse]; exact h1

def Prove2MeStableDominationThreshold.Inv {V : Type*} (L : ℕ) (H : SimpleGraph V)
    (segs : Finset (List V)) : Prop :=
  (∀ s ∈ segs, s ≠ [] ∧ s.Nodup ∧ List.IsChain H.Adj s ∧ s.length ≤ 2 * L ∧
      (s.length < L → ∀ x ∈ s, ∀ y, H.Adj x y → y ∈ s)) ∧
  (∀ x, ∃! s, s ∈ segs ∧ x ∈ s)

theorem Prove2MeStableDominationThreshold.split_props {V : Type*} [DecidableEq V] (L : ℕ) (hL : 1 ≤ L)
    (R : V → V → Prop) (m : List V) (hn : m.Nodup) (hc : List.IsChain R m) (hne : m ≠ []) :
    (∀ t ∈ splitSeg L m, t ≠ [] ∧ t.Nodup ∧ List.IsChain R t ∧ (t.length < L → t = m)) ∧
    (∀ a, a ∈ m ↔ ∃ t ∈ splitSeg L m, a ∈ t) ∧
    (∀ a, ∀ t1 ∈ splitSeg L m, ∀ t2 ∈ splitSeg L m, a ∈ t1 → a ∈ t2 → t1 = t2) := by
  have hlen : 0 < m.length := List.length_pos_of_ne_nil hne
  unfold splitSeg
  split_ifs with h
  · have htd := List.take_append_drop (m.length / 2) m
    have hnd : (m.take (m.length / 2) ++ m.drop (m.length / 2)).Nodup := by rw [htd]; exact hn
    rw [List.nodup_append] at hnd
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · refine ⟨?_, hnd.1, hc.take _, ?_⟩
        · intro h0
          have h1 : (m.take (m.length / 2)).length = 0 := by rw [h0]; rfl
          rw [List.length_take] at h1; omega
        · intro h0; simp at h0; omega
      · refine ⟨?_, hnd.2.1, hc.drop _, ?_⟩
        · intro h0
          have h1 : (m.drop (m.length / 2)).length = 0 := by rw [h0]; rfl
          rw [List.length_drop] at h1; omega
        · intro h0; simp at h0; omega
    · intro a
      constructor
      · intro ha
        rw [← htd, List.mem_append] at ha
        rcases ha with ha | ha
        · exact ⟨_, by simp, ha⟩
        · exact ⟨_, by simp, ha⟩
      · rintro ⟨t, ht, hat⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact List.mem_of_mem_take hat
        · exact List.mem_of_mem_drop hat
    · intro a t1 h1 t2 h2 ha1 ha2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · exact absurd rfl (hnd.2.2 a ha1 a ha2)
      · exact absurd rfl (hnd.2.2 a ha2 a ha1)
      · rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht; simp at ht; subst ht; exact ⟨hne, hn, hc, fun _ => rfl⟩
    · intro a; simp
    · intro a t1 h1 t2 h2 _ _; simp at h1 h2; rw [h1, h2]

theorem Prove2MeStableDominationThreshold.segOf_mem {V : Type*} (segs : Finset (List V)) (x : V)
    (h : ∃ s ∈ segs, x ∈ s) : segOf segs x ∈ segs ∧ x ∈ segOf segs x := by
  classical
  unfold segOf
  rw [dif_pos h]
  exact h.choose_spec

theorem Prove2MeStableDominationThreshold.join_inv {V : Type*} [DecidableEq V] (L : ℕ) (hL : 1 ≤ L)
    (H H' : SimpleGraph V) (segs : Finset (List V)) (x y : V) (hI : Inv L H segs)
    (hle : ∀ a b, H.Adj a b → H'.Adj a b)
    (hge : ∀ a b, H'.Adj a b → H.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hxy : H'.Adj x y)
    (hdx : ∀ a b, H.Adj x a → H.Adj x b → a = b) (hdy : ∀ a b, H.Adj y a → H.Adj y b → a = b) :
    Inv L H' (join L segs x y) := by
  obtain ⟨hI1, hI2⟩ := hI
  have hsx := segOf_mem segs x (by obtain ⟨s, h, _⟩ := hI2 x; exact ⟨s, h⟩)
  have hsy := segOf_mem segs y (by obtain ⟨s, h, _⟩ := hI2 y; exact ⟨s, h⟩)
  have uniq : ∀ z s t, s ∈ segs → z ∈ s → t ∈ segs → z ∈ t → s = t := by
    intro z s t hs hzs ht hzt
    obtain ⟨u, _, hu⟩ := hI2 z
    exact (hu s ⟨hs, hzs⟩).trans (hu t ⟨ht, hzt⟩).symm
  set sx := segOf segs x with hsxdef
  set sy := segOf segs y with hsydef
  unfold join
  rw [← hsxdef, ← hsydef]
  split_ifs with hc
  · refine ⟨?_, hI2⟩
    intro s hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI1 s hs
    refine ⟨h1, h2, h3.imp (fun a b h => hle a b h), h4, ?_⟩
    intro hlt a ha b hab
    rcases hge a b hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h5 hlt a ha b h
    · have : s = sx := uniq a s sx hs ha hsx.1 hsx.2
      subst this
      rcases hc with hc | hc
      · rw [hc]; exact hsy.2
      · omega
    · have : s = sy := uniq a s sy hs ha hsy.1 hsy.2
      subst this
      rcases hc with hc | hc
      · rw [← hc]; exact hsx.2
      · omega
  · push_neg at hc
    obtain ⟨hne, hshort⟩ := hc
    obtain ⟨x1, x2, x3, x4, x5⟩ := hI1 sx hsx.1
    obtain ⟨y1, y2, y3, y4, y5⟩ := hI1 sy hsy.1
    set m := toEnd sx x ++ toStart sy y with hm
    have hmem : ∀ a, a ∈ m ↔ a ∈ sx ∨ a ∈ sy := by
      intro a; rw [hm, List.mem_append, toEnd_mem, toStart_mem]
    have hmn : m.Nodup := by
      rw [hm, List.nodup_append]
      refine ⟨toEnd_nodup _ _ x2, toStart_nodup _ _ y2, ?_⟩
      intro a ha b hb hab
      subst hab
      rw [toEnd_mem] at ha; rw [toStart_mem] at hb
      exact hne (uniq a sx sy hsx.1 ha hsy.1 hb)
    have hmc : List.IsChain H'.Adj m := by
      rw [hm]
      refine List.IsChain.append (toEnd_chain H' _ _ (x3.imp (fun a b h => hle a b h)))
        (toStart_chain H' _ _ (y3.imp (fun a b h => hle a b h))) ?_
      intro a ha b hb
      rw [toEnd_last H sx x3 x2 x hsx.2 hdx] at ha
      rw [toStart_head H sy y3 y2 y hsy.2 hdy] at hb
      simp at ha hb; subst ha; subst hb; exact hxy
    have hmne : m ≠ [] := by
      intro h0; have := (hmem x).2 (Or.inl hsx.2); rw [h0] at this; simp at this
    have hmlen : m.length = sx.length + sy.length := by
      rw [hm, List.length_append, toEnd_len, toStart_len]
    obtain ⟨sp1, sp2, sp3⟩ := split_props L hL H'.Adj m hmn hmc hmne
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [Finset.mem_union] at hs
      rcases hs with hs | hs
      · have hs' := hs
        rw [Finset.mem_erase, Finset.mem_erase] at hs'
        obtain ⟨hsy', hsx', hs0⟩ := hs'
        obtain ⟨h1, h2, h3, h4, h5⟩ := hI1 s hs0
        refine ⟨h1, h2, h3.imp (fun a b h => hle a b h), h4, ?_⟩
        intro hlt a ha b hab
        rcases hge a b hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h5 hlt a ha b h
        · exact absurd (uniq a s sx hs0 ha hsx.1 hsx.2) hsx'
        · exact absurd (uniq a s sy hs0 ha hsy.1 hsy.2) hsy'
      · obtain ⟨t1, t2, t3, t4⟩ := sp1 s hs
        refine ⟨t1, t2, t3, splitSeg_len L m (by omega) s hs, ?_⟩
        intro hlt a ha b hab
        have hsm := t4 hlt
        subst hsm
        have hxs : sx.length < L := by omega
        have hys : sy.length < L := by omega
        rw [hmem] at ha ⊢
        rcases hge a b hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ha with ha | ha
          · exact Or.inl (x5 hxs a ha b h)
          · exact Or.inr (y5 hys a ha b h)
        · exact Or.inr hsy.2
        · exact Or.inl hsx.2
    · intro z
      by_cases hz : z ∈ sx ∨ z ∈ sy
      · obtain ⟨t, ht, hzt⟩ := (sp2 z).1 ((hmem z).2 hz)
        refine ⟨t, ⟨Finset.mem_union_right _ ht, hzt⟩, ?_⟩
        rintro s ⟨hs, hzs⟩
        rw [Finset.mem_union] at hs
        rcases hs with hs | hs
        · rw [Finset.mem_erase, Finset.mem_erase] at hs
          rcases hz with hz | hz
          · exact absurd (uniq z s sx hs.2.2 hzs hsx.1 hz) hs.2.1
          · exact absurd (uniq z s sy hs.2.2 hzs hsy.1 hz) hs.1
        · exact sp3 z s hs t ht hzs hzt
      · push_neg at hz
        obtain ⟨u, ⟨hu, hzu⟩, huu⟩ := hI2 z
        have hux : u ≠ sx := fun h => hz.1 (h ▸ hzu)
        have huy : u ≠ sy := fun h => hz.2 (h ▸ hzu)
        refine ⟨u, ⟨Finset.mem_union_left _ (by simp [hux, huy, hu]), hzu⟩, ?_⟩
        rintro s ⟨hs, hzs⟩
        rw [Finset.mem_union] at hs
        rcases hs with hs | hs
        · rw [Finset.mem_erase, Finset.mem_erase] at hs
          exact huu s ⟨hs.2.2, hzs⟩
        · have := (sp2 z).2 ⟨s, hs, hzs⟩
          rw [hmem] at this
          rcases this with h | h
          · exact absurd h hz.1
          · exact absurd h hz.2

def Prove2MeStableDominationThreshold.Hg {V : Type*} (G : SimpleGraph V) (v : V) (P : Set V) :
    SimpleGraph V where
  Adj a b := G.Adj a b ∧ ((a ≠ v ∧ b ≠ v) ∨ (a = v ∧ b ∈ P) ∨ (b = v ∧ a ∈ P))
  symm := ⟨fun a b h => ⟨h.1.symm, by rcases h with ⟨_, h⟩; tauto⟩⟩
  loopless := ⟨fun a h => G.irrefl h.1⟩

theorem Prove2MeStableDominationThreshold.fold_inv {n : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (G : SimpleGraph (Fin (n+1))) (hG : BoundedDegree G 2) :
    ∀ (l : List (Fin (n+1))), l.Nodup → (∀ u ∈ l, G.Adj (Fin.last n) u) →
    ∀ (P : Finset (Fin (n+1))) (segs : Finset (List (Fin (n+1)))),
      (∀ u ∈ P, G.Adj (Fin.last n) u) → (∀ u ∈ l, u ∉ P) → P.card + l.length ≤ 2 →
      Inv L (Hg G (Fin.last n) (P : Set (Fin (n+1)))) segs →
      Inv L (Hg G (Fin.last n) ((P ∪ l.toFinset : Finset (Fin (n+1))) : Set (Fin (n+1))))
        (l.foldl (fun acc u => join L acc (Fin.last n) u) segs) := by
  intro l
  induction l with
  | nil => intro _ _ P segs _ _ _ h; simpa using h
  | cons u l ih =>
    intro hnd hadj P segs hP hdis hcard hI
    simp only [List.foldl_cons]
    have hu := hadj u (by simp)
    have huP : u ∉ P := hdis u (by simp)
    have hj : Inv L (Hg G (Fin.last n) ((insert u P : Finset (Fin (n+1))) : Set (Fin (n+1))))
        (join L segs (Fin.last n) u) := by
      apply join_inv L hL _ _ segs _ _ hI
      · intro a b h
        refine ⟨h.1, ?_⟩
        rcases h.2 with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inl h2
        · exact Or.inr (Or.inl ⟨h2, by simp [h3]⟩)
        · exact Or.inr (Or.inr ⟨h2, by simp [h3]⟩)
      · intro a b h
        obtain ⟨h1, h2⟩ := h
        rcases h2 with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · left; exact ⟨h1, Or.inl h2⟩
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h3
          rcases h3 with rfl | h3
          · right; left; exact ⟨h2, rfl⟩
          · left; exact ⟨h1, Or.inr (Or.inl ⟨h2, h3⟩)⟩
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h3
          rcases h3 with rfl | h3
          · right; right; exact ⟨rfl, h2⟩
          · left; exact ⟨h1, Or.inr (Or.inr ⟨h2, h3⟩)⟩
      · exact ⟨hu, Or.inr (Or.inl ⟨rfl, by simp⟩)⟩
      · intro a b ha hb
        have hPc : P.card ≤ 1 := by simp at hcard; omega
        have ma : a ∈ P := by
          rcases ha.2 with h2 | ⟨_, h3⟩ | ⟨h2, _⟩
          · exact absurd rfl h2.1
          · exact h3
          · exact absurd (h2 ▸ ha.1) (G.irrefl)
        have mb : b ∈ P := by
          rcases hb.2 with h2 | ⟨_, h3⟩ | ⟨h2, _⟩
          · exact absurd rfl h2.1
          · exact h3
          · exact absurd (h2 ▸ hb.1) (G.irrefl)
        exact Finset.card_le_one.1 hPc a ma b mb
      · intro a b ha hb
        have hav : a ≠ Fin.last n := by
          rintro rfl
          rcases ha.2 with h2 | ⟨h2, _⟩ | ⟨_, h3⟩
          · exact h2.2 rfl
          · exact absurd h2.symm (G.ne_of_adj hu)
          · exact huP h3
        have hbv : b ≠ Fin.last n := by
          rintro rfl
          rcases hb.2 with h2 | ⟨h2, _⟩ | ⟨_, h3⟩
          · exact h2.2 rfl
          · exact absurd h2.symm (G.ne_of_adj hu)
          · exact huP h3
        by_contra hab
        classical
        have hsub : ({Fin.last n, a, b} : Finset (Fin (n+1))) ⊆
            Finset.univ.filter (fun y => G.Adj u y) := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hy with rfl | rfl | rfl
          · exact hu.symm
          · exact ha.1
          · exact hb.1
        have h3 : ({Fin.last n, a, b} : Finset (Fin (n+1))).card = 3 := by
          rw [Finset.card_eq_three]
          exact ⟨_, _, _, fun h => hav h.symm, fun h => hbv h.symm, hab, rfl⟩
        have := Finset.card_le_card hsub
        have := nbr_card G hG u
        omega
    have := ih (List.nodup_cons.1 hnd).2 (fun w hw => hadj w (by simp [hw])) (insert u P)
      (join L segs (Fin.last n) u) (by
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact hu
        · exact hP w hw)
      (by
        intro w hw hw2
        rw [Finset.mem_insert] at hw2
        rcases hw2 with rfl | hw2
        · exact (List.nodup_cons.1 hnd).1 hw
        · exact hdis w (by simp [hw]) hw2)
      (by rw [Finset.card_insert_of_notMem huP]; simp at hcard; omega) hj
    have heq : (insert u P ∪ l.toFinset : Finset (Fin (n+1))) = P ∪ (u :: l).toFinset := by
      ext w; simp
    rw [heq] at this
    exact this

theorem Prove2MeStableDominationThreshold.base_inv {n : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (G : SimpleGraph (Fin (n+1))) (segs : Finset (List (Fin n))) (hI : Inv L (previous G) segs) :
    Inv L (Hg G (Fin.last n) ((∅ : Finset (Fin (n+1))) : Set (Fin (n+1))))
      (insert [Fin.last n] (liftSegs segs)) := by
  obtain ⟨hI1, hI2⟩ := hI
  have hadj : ∀ a b : Fin n, (previous G).Adj a b →
      (Hg G (Fin.last n) ((∅ : Finset (Fin (n+1))) : Set (Fin (n+1)))).Adj a.castSucc b.castSucc := by
    intro a b h
    exact ⟨h, Or.inl ⟨Fin.castSucc_ne_last a, Fin.castSucc_ne_last b⟩⟩
  have hnolast : ∀ y, (Hg G (Fin.last n) ((∅ : Finset (Fin (n+1))) : Set (Fin (n+1)))).Adj
      (Fin.last n) y → False := by
    intro y h
    rcases h.2 with h2 | ⟨_, h3⟩ | ⟨h2, h3⟩
    · exact h2.1 rfl
    · simp at h3
    · simp at h3
  have hnolast' : ∀ y, (Hg G (Fin.last n) ((∅ : Finset (Fin (n+1))) : Set (Fin (n+1)))).Adj
      y (Fin.last n) → False := fun y h => hnolast y h.symm
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [Finset.mem_insert] at hs
    rcases hs with rfl | hs
    · refine ⟨by simp, by simp, by simp, by simp; omega, ?_⟩
      intro _ x hx y hxy
      simp at hx; subst hx
      exact (hnolast y hxy).elim
    · simp only [liftSegs, Finset.mem_map, Function.Embedding.coeFn_mk] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI1 t ht
      refine ⟨by simpa using h1, h2.map (Fin.castSucc_injective n), ?_, by simpa using h4, ?_⟩
      · rw [List.isChain_map]
        exact h3.imp (fun a b h => hadj a b h)
      · intro hlt x hx y hxy
        simp only [List.length_map] at hlt
        simp only [List.mem_map] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        have hy : y ≠ Fin.last n := fun h => hnolast' _ (h ▸ hxy)
        obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hy
        exact ⟨b, h5 hlt a ha b hxy.1, rfl⟩
  · intro x
    by_cases hx : x = Fin.last n
    · subst hx
      refine ⟨[Fin.last n], ⟨by simp, by simp⟩, ?_⟩
      rintro s ⟨hs, hxs⟩
      rw [Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · rfl
      · simp only [liftSegs, Finset.mem_map, Function.Embedding.coeFn_mk] at hs
        obtain ⟨t, _, rfl⟩ := hs
        simp only [List.mem_map] at hxs
        obtain ⟨a, _, ha⟩ := hxs
        exact absurd ha (Fin.castSucc_ne_last a)
    · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hx
      obtain ⟨t, ⟨ht, hat⟩, hu⟩ := hI2 a
      refine ⟨t.map Fin.castSucc, ⟨?_, ?_⟩, ?_⟩
      · apply Finset.mem_insert_of_mem
        simp only [liftSegs, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨t, ht, rfl⟩
      · exact List.mem_map_of_mem hat
      · rintro s ⟨hs, hxs⟩
        rw [Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · simp at hxs
        · simp only [liftSegs, Finset.mem_map, Function.Embedding.coeFn_mk] at hs
          obtain ⟨t', ht', rfl⟩ := hs
          simp only [List.mem_map] at hxs
          obtain ⟨a', ha', haa⟩ := hxs
          have := Fin.castSucc_injective n haa
          subst this
          rw [hu t' ⟨ht', ha'⟩]

theorem Prove2MeStableDominationThreshold.inv_St (L : ℕ) (hL : 1 ≤ L) :
    ∀ n (G : SimpleGraph (Fin n)), BoundedDegree G 2 → Inv L G (St L n G)
  | 0, G, _ => by
    refine ⟨by simp [St], fun x => x.elim0⟩
  | n+1, G, hG => by
    classical
    have hprev := inv_St L hL n (previous G) (prev_bounded G hG)
    have hb := base_inv L hL G _ hprev
    have hf := fold_inv L hL G hG (Finset.univ.filter (fun u => G.Adj (Fin.last n) u)).toList
      (Finset.nodup_toList _) (by intro u hu; simpa using hu) ∅ _ (by simp) (by simp)
      (by rw [Finset.length_toList]; simpa using nbr_card G hG (Fin.last n)) hb
    have hgr : Hg G (Fin.last n) ((∅ ∪ (Finset.univ.filter (fun u => G.Adj (Fin.last n) u)).toList.toFinset :
        Finset (Fin (n+1))) : Set (Fin (n+1))) = G := by
      ext a b
      simp only [Hg, Finset.toList_toFinset, Finset.empty_union, Finset.coe_filter,
        Finset.mem_univ, true_and, Set.mem_setOf_eq]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        by_cases ha : a = Fin.last n
        · subst ha; right; left; exact ⟨rfl, h⟩
        · by_cases hb : b = Fin.last n
          · subst hb; right; right; exact ⟨rfl, h.symm⟩
          · left; exact ⟨ha, hb⟩
    rw [hgr] at hf
    simpa only [St] using hf

theorem Prove2MeStableDominationThreshold.approx_of_inv {n : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (G : SimpleGraph (Fin n)) (hG : BoundedDegree G 2) (segs : Finset (List (Fin n)))
    (hI : Inv L G segs) :
    Dominates G (segs.biUnion pd) ∧ L * (segs.biUnion pd).card ≤ (L + 2) * optimum G := by
  classical
  obtain ⟨hI1, hI2⟩ := hI
  have hdisj : ∀ s ∈ segs, ∀ t ∈ segs, s ≠ t → Disjoint s.toFinset t.toFinset := by
    intro s hs t ht hst
    rw [Finset.disjoint_left]
    intro x hxs hxt
    obtain ⟨u, _, hu⟩ := hI2 x
    exact hst ((hu s ⟨hs, List.mem_toFinset.1 hxs⟩).trans (hu t ⟨ht, List.mem_toFinset.1 hxt⟩).symm)
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨s, ⟨hs, hxs⟩, _⟩ := hI2 x
    rcases (pd_spec G s (hI1 s hs).2.2.1).2.2 x hxs with h | ⟨u, hu, hxu⟩
    · left; exact Finset.mem_biUnion.2 ⟨s, hs, h⟩
    · right; exact ⟨u, Finset.mem_biUnion.2 ⟨s, hs, hu⟩, hxu⟩
  · obtain ⟨Ds, hDs, hDsc⟩ := opt_attained G
    rw [← hDsc]
    set sh := segs.filter (fun s => s.length < L)
    set lg := segs.filter (fun s => ¬ s.length < L)
    set Rest := lg.biUnion List.toFinset
    have hcost : (segs.biUnion pd).card ≤ ∑ s ∈ sh, (s.length + 2) / 3 + ∑ s ∈ lg, (s.length + 2) / 3 := by
      rw [Finset.sum_filter_add_sum_filter_not]
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun s hs => ?_)
      exact (pd_spec G s (hI1 s hs).2.2.1).2.1
    have hshort : ∀ s ∈ sh, (s.length + 2) / 3 ≤ (Ds ∩ s.toFinset).card := by
      intro s hs
      rw [Finset.mem_filter] at hs
      have hcl := (hI1 s hs.1).2.2.2.2 hs.2
      have := lower_part G hG Ds s.toFinset hDs (by
        intro x hx y hxy; exact List.mem_toFinset.2 (hcl x (List.mem_toFinset.1 hx) y hxy))
      rw [List.toFinset_card_of_nodup (hI1 s hs.1).2.1] at this
      omega
    have hRestclosed : ∀ x ∈ Rest, ∀ y, G.Adj x y → y ∈ Rest := by
      intro x hx y hxy
      simp only [Rest, Finset.mem_biUnion, lg, Finset.mem_filter, List.mem_toFinset] at hx ⊢
      obtain ⟨s, ⟨hs, hsl⟩, hxs⟩ := hx
      obtain ⟨t, ⟨ht, hyt⟩, _⟩ := hI2 y
      refine ⟨t, ⟨ht, ?_⟩, hyt⟩
      intro htl
      have hxt := (hI1 t ht).2.2.2.2 htl y hyt x hxy.symm
      obtain ⟨u, _, hu⟩ := hI2 x
      have : s = t := (hu s ⟨hs, hxs⟩).trans (hu t ⟨ht, hxt⟩).symm
      exact hsl (this ▸ htl)
    have hRestcard : Rest.card = ∑ s ∈ lg, s.length := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s hs => ?_
        exact List.toFinset_card_of_nodup (hI1 s (Finset.mem_filter.1 hs).1).2.1
      · intro s hs t ht hst
        exact hdisj s (Finset.mem_filter.1 hs).1 t (Finset.mem_filter.1 ht).1 hst
    have hRestlow := lower_part G hG Ds Rest hDs hRestclosed
    have hlong : 3 * (L * ∑ s ∈ lg, (s.length + 2) / 3) ≤ (L + 2) * Rest.card := by
      rw [hRestcard, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have hsl := (Finset.mem_filter.1 hs).2
      have h3 : 3 * ((s.length + 2) / 3) ≤ s.length + 2 := Nat.mul_div_le _ _
      have : 3 * (L * ((s.length + 2) / 3)) ≤ L * (s.length + 2) := by
        calc 3 * (L * ((s.length + 2) / 3)) = L * (3 * ((s.length + 2) / 3)) := by ring
          _ ≤ L * (s.length + 2) := Nat.mul_le_mul_left _ h3
      nlinarith
    have hsplit : ∑ s ∈ sh, (Ds ∩ s.toFinset).card + (Ds ∩ Rest).card ≤ Ds.card := by
      have hRest' : (Ds ∩ Rest).card = ∑ s ∈ lg, (Ds ∩ s.toFinset).card := by
        rw [Finset.inter_biUnion, Finset.card_biUnion]
        intro s hs t ht hst
        exact (hdisj s (Finset.mem_filter.1 hs).1 t (Finset.mem_filter.1 ht).1 hst).mono
          Finset.inter_subset_right Finset.inter_subset_right
      rw [hRest', Finset.sum_filter_add_sum_filter_not, ← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_biUnion, Finset.mem_inter] at hx
        obtain ⟨_, _, hx, _⟩ := hx
        exact hx
      · intro s hs t ht hst
        exact (hdisj s hs t ht hst).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsh := Finset.sum_le_sum hshort
    generalize (segs.biUnion pd).card = c at *
    generalize ∑ s ∈ sh, (s.length + 2) / 3 = A at *
    generalize ∑ s ∈ lg, (s.length + 2) / 3 = B at *
    generalize ∑ s ∈ sh, (Ds ∩ s.toFinset).card = C at *
    generalize (Ds ∩ Rest).card = E at *
    generalize Rest.card = Rc at *
    have h1 : L * B ≤ (L + 2) * E := by nlinarith
    have h2 : L * c ≤ L * A + L * B := by nlinarith
    have h3 : L * A ≤ L * C := Nat.mul_le_mul_left _ hsh
    nlinarith

theorem Prove2MeStableDominationThreshold.fold_dist {V : Type*} [DecidableEq V] (L : ℕ)
    (hL : 1 ≤ L) (x : V) : ∀ (l : List V) (segs : Finset (List V)),
    (∀ s ∈ segs, s.length ≤ 2 * L) →
    (segs.biUnion pd \ (l.foldl (fun acc u => join L acc x u) segs).biUnion pd).card +
      ((l.foldl (fun acc u => join L acc x u) segs).biUnion pd \ segs.biUnion pd).card
        ≤ 8 * L * l.length ∧
    ∀ s ∈ l.foldl (fun acc u => join L acc x u) segs, s.length ≤ 2 * L
  | [], segs, h => by simpa using h
  | u :: l, segs, h => by
    simp only [List.foldl_cons]
    have hj := join_len L hL segs x u h
    obtain ⟨h1, h2⟩ := fold_dist L hL x l (join L segs x u) hj
    refine ⟨?_, h2⟩
    have := join_dist L hL segs x u h
    have := dist_tri (segs.biUnion pd) ((join L segs x u).biUnion pd)
      ((l.foldl (fun acc u => join L acc x u) (join L segs x u)).biUnion pd)
    simp only [List.length_cons]
    nlinarith

theorem Prove2MeStableDominationThreshold.St_len (L : ℕ) (hL : 1 ≤ L) :
    ∀ n (G : SimpleGraph (Fin n)), ∀ s ∈ St L n G, s.length ≤ 2 * L
  | 0, G => by simp [St]
  | n+1, G => by
    classical
    simp only [St]
    refine (fold_dist L hL _ _ _ ?_).2
    intro s hs
    rw [Finset.mem_insert] at hs
    rcases hs with rfl | hs
    · simp; omega
    · simp only [liftSegs, Finset.mem_map, Function.Embedding.coeFn_mk] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      simpa using St_len L hL n (previous G) t ht

theorem Prove2MeStableDominationThreshold.lift_biUnion {n : ℕ} (X : Finset (List (Fin n))) :
    lift (X.biUnion pd) = (liftSegs X).biUnion pd := by
  ext y
  simp only [lift, liftSegs, Finset.mem_map, Finset.mem_biUnion, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ⟨s, hs, has⟩, rfl⟩
    refine ⟨s.map Fin.castSucc, ⟨s, hs, rfl⟩, ?_⟩
    have := pd_map (⟨Fin.castSucc, Fin.castSucc_injective n⟩ : Fin n ↪ Fin (n+1)) s
    simp only [Function.Embedding.coeFn_mk] at this
    rw [this]; exact Finset.mem_map_of_mem _ has
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    have := pd_map (⟨Fin.castSucc, Fin.castSucc_injective n⟩ : Fin n ↪ Fin (n+1)) s
    simp only [Function.Embedding.coeFn_mk] at this
    rw [this, Finset.mem_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨a, ⟨s, hs, ha⟩, rfl⟩

theorem Prove2MeStableDominationThreshold.recourse_bound (L : ℕ) (hL : 1 ≤ L) (n : ℕ)
    (G : SimpleGraph (Fin (n+1))) (hG : BoundedDegree G 2) :
    recourse (Sgy L) G ≤ 20 * L := by
  classical
  unfold recourse Sgy
  simp only
  rw [lift_biUnion]
  simp only [St]
  set X0 := liftSegs (St L n (previous G))
  have hX0 : ∀ s ∈ X0, s.length ≤ 2 * L := by
    intro s hs
    simp only [X0, liftSegs, Finset.mem_map, Function.Embedding.coeFn_mk] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    simpa using St_len L hL n (previous G) t ht
  have hX1 : ∀ s ∈ insert [Fin.last n] X0, s.length ≤ 2 * L := by
    intro s hs
    rw [Finset.mem_insert] at hs
    rcases hs with rfl | hs
    · simp; omega
    · exact hX0 s hs
  obtain ⟨hf, _⟩ := fold_dist L hL (Fin.last n)
    (Finset.univ.filter (fun u => G.Adj (Fin.last n) u)).toList _ hX1
  have hlen : (Finset.univ.filter (fun u => G.Adj (Fin.last n) u)).toList.length ≤ 2 := by
    rw [Finset.length_toList]
    convert nbr_card G hG (Fin.last n)
  have d1 := dD X0 (insert [Fin.last n] X0)
  have d2 := dD (insert [Fin.last n] X0) X0
  have e1 : X0 \ insert [Fin.last n] X0 = ∅ := by
    ext s; simp; tauto
  have e2 : ∑ s ∈ insert [Fin.last n] X0 \ X0, s.length ≤ 1 := by
    calc _ ≤ ∑ s ∈ ({[Fin.last n]} : Finset (List (Fin (n+1)))), s.length := by
          apply Finset.sum_le_sum_of_subset
          intro s; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
      _ = 1 := by simp
  rw [e1, Finset.sum_empty] at d1
  have := dist_tri (X0.biUnion pd) ((insert [Fin.last n] X0).biUnion pd)
    (((Finset.univ.filter (fun u => G.Adj (Fin.last n) u)).toList.foldl
      (fun acc u => join L acc (Fin.last n) u) (insert [Fin.last n] X0)).biUnion pd)
  have h8 : 8 * L * (Finset.univ.filter (fun u => G.Adj (Fin.last n) u)).toList.length ≤ 16 * L := by
    nlinarith
  omega
end

theorem Prove2MeStableDominationThreshold.degree_two_scheme_proof (ε : ℝ) (_hε : 0 < ε) :
    ∃ R : ℕ, ∃ S : Strategy, Approximates S 2 ε ∧
      ∀ n (G : SimpleGraph (Fin (n+1))), BoundedDegree G 2 → recourse S G ≤ R := by
  set L : ℕ := ⌈2 / ε⌉₊ + 1 with hLdef
  have hL : 1 ≤ L := by omega
  refine ⟨20 * L, Sgy L, ?_, fun n G hG => recourse_bound L hL n G hG⟩
  intro n G hG
  obtain ⟨hdom, hcard⟩ := approx_of_inv L hL G hG _ (inv_St L hL n G hG)
  refine ⟨hdom, ?_⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hL2 : 2 / ε ≤ (L : ℝ) := by
    have := Nat.le_ceil (2 / ε)
    rw [hLdef]; push_cast; linarith
  have h2 : 2 ≤ ε * L := by
    rw [div_le_iff₀ _hε] at hL2; linarith
  have hc : (L : ℝ) * ((Sgy L n G).card : ℝ) ≤ ((L : ℝ) + 2) * (optimum G : ℝ) := by
    exact_mod_cast hcard
  have hopt : (0 : ℝ) ≤ optimum G := Nat.cast_nonneg _
  have : (L : ℝ) * ((Sgy L n G).card : ℝ) ≤ (L : ℝ) * ((1 + ε) * optimum G) := by
    nlinarith
  exact le_of_mul_le_mul_left this hLpos

