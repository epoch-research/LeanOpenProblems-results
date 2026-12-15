import Submission.Wings
import Submission.Switch

namespace EP713
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V} {w : Wing V}

theorem Wing.Ok.echo (h : w.Ok F) : ∃ t : Wing V, Duet F w t := by
  obtain ⟨f, hf, hm⟩ := F.copy (insert (w.a.p 0) w.mid) w.a.colors
  let t := w.map f
  have ht : t.Ok F := h.map hf hm
  have src : t.a.p 0 = w.a.p 0 := hf.fix _ (mem_insert_self ..)
  have fixed (s : Stroke V) (hs : s.colors ⊆ w.mid) : (s.map f).label = s.label :=
    funext fun i => hf.fix _ (mem_insert.mpr (.inr (hs (s.label_mem i))))
  have hb : t.b.label = w.b.label := fixed w.b (subset_union_left.trans subset_union_left)
  have hc : t.c.label = w.c.label := fixed w.c (subset_union_right.trans subset_union_left)
  have hd : t.d.label = w.d.label := fixed w.d subset_union_right
  -- Over the fixed rank-37 base the copied first stroke adds another 12.
  have gen : F.d (w.seed ∪ t.a.colors) = 61 := by
    have seed := h.gen
    unfold Wing.seed at seed ⊢
    have base : F.d (insert (w.a.p 0) w.mid) = 37 := by
      dcalc [seed, h.mid_rank, h.ha.colors, h.ha.unit (Nat.zero_le 12),
        F.D.add1 (w.a.p 0) w.mid, F.D.sub (insert (w.a.p 0) w.mid) w.a.colors]
    rw [show t.a.colors = w.a.colors.image f from w.a.map_colors f]
    dcalc [hf.fresh w.a.colors, seed, base]
  -- Only the last stroke may need changing; its start and labels stay fixed.
  by_cases e : w.e.p 12 = t.e.p 12
  · obtain ⟨s, hg, hl, hp, ne⟩ := ht.he.change
    refine ⟨{ t with e := s }, h, ?_, src, hb, hc, hd, gen, ?_⟩
    · exact ⟨ht.ha, ht.hb, ht.hc, ht.hd, hg, ht.ab, ht.bc, ht.cd,
        hp.trans ht.de, hl.trans ht.ea, ht.gen⟩
    · exact fun eq => ne (eq.symm.trans e)
  · exact ⟨t, h, ht, src, hb, hc, hd, gen, e⟩

end EP713
