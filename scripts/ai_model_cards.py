"""Model-card registry for AI-assisted development acknowledgements.

Injected into narrative / TeX builds at:
  <!-- AI_MODEL_TOOL_BULLETS --> … <!-- /AI_MODEL_TOOL_BULLETS -->
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class ModelCard:
    label: str
    cite_key: str
    tool_note: str
    bib_entry_type: str
    bib_fields: dict[str, str]


MODEL_CARDS: tuple[ModelCard, ...] = (
    ModelCard(
        label="Grok Bot",
        cite_key="ai-grok-bot",
        tool_note=(
            "agent for Lean 4 / Mathlib formalization and lake build repair, "
            "and author of the WeakPathwiseIto writeup: the paraphrased paper "
            "boxes and the mathematical-English summaries of every Lean module, "
            "plus the md -> tex -> pdf pipeline."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{xAI} and {Anysphere, Inc.}",
            "title": "Grok Bot",
            "howpublished": "AI agent, \\url{https://cursor.com}",
            "year": "2026",
            "note": "Wrote the module summaries and paraphrased paper boxes of the WeakPathwiseIto writeup, 2026-12-01",
        },
    ),
)
