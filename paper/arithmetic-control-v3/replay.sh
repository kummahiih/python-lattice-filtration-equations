#!/bin/sh
# From any directory, using the repository toolchain and Python 3.10+.
set -eu
cd "$(dirname "$0")/../.."
d=paper/arithmetic-control-v3
lake env lean --version
lake build FlagExamples ExteriorStage RootStabilityMargin
lake env leanchecker -v IndexCharts ChartSubgroups AgreementLiftCount \
    ScaledThreshold RootStabilityMargin BoundedFlagSearch ExteriorStage \
    FlagRealizations FlagExamples
lake env lean -DwarningAsError=true "$d/Audit.lean"
python -I -S -B verify_arithmetic_flag_control.py
python -I -S -B "$d/verify_flags.py"
