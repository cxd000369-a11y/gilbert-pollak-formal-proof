# Historical records

These files describe earlier activity. The [fresh release evidence](../../lean/evidence/logs/status.tsv) has its own commands, paths and times. None of the historical exit codes was used as a substitute for running a check.

## Full formalization

- [DELIVERY-SHA256SUMS](DELIVERY-SHA256SUMS) identifies five original objects. [original-manifest.sha256](original-manifest.sha256) lists the 163 non-manifest files in the recovered main ZIP. The [source-only list](source-99.sha256) gives the 99 inputs common to the ZIP and the text handoff.
- [GP-Ordinary-report-public.md](GP-Ordinary-report-public.md) contains the full mathematical route and change notes with private links removed. [GP-Ordinary-audit.md](GP-Ordinary-audit.md) is the original technical audit text.
- [lean/](lean/) contains all 52 historical driver, status, exit and log files. [The historical record](lean/logs/status.tsv) is dated 13 December 2026 UTC. Paths such as `/workspace/work/full` refer to the earlier environment.
- The other twelve output files are the three replay lists, the source index, seven table files and the Chinese offline guide. They have identical bytes across the historical delivery and the fresh checks. This edition keeps one set in [lean/evidence](../../lean/evidence/) and [lean/Guide.html](../../lean/Guide.html). Compare [logical-matches.tsv](../kernel-replay/logical-matches.tsv) to the historical manifest.

## Earlier work

[section5-history.md](section5-history.md) records an earlier, partial formalization. The [earlier 76-file list](previous-76.sha256) includes the inputs used to check historical reuse. [178-delivery.sha256](178-delivery.sha256) belongs to the earlier paper review edition. The original member names and paths in these manifests refer to those historical packages.

For the current public files, run `sha256sum -c evidence/SHA256SUMS` from the repository root. The [provenance record](../../docs/provenance.md) explains what was preserved privately, how the original ZIP was recovered, and how to check it against the public sources.
