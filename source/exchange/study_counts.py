"""Count target classifications after the separate checks of each calculation."""
from collections import Counter
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def outcomes(obj):
    if isinstance(obj, dict):
        if 'augmented' in obj and 'target' in obj:
            yield obj['status']
        else:
            for value in obj.values():
                yield from outcomes(value)
    elif isinstance(obj, list):
        for value in obj:
            yield from outcomes(value)


def main():
    clock = HERE / 'clock-free-exchange'
    distribution = HERE / 'energy-distribution'
    files = [clock/'systems.json', clock/'shared.json', clock/'limits.json',
             distribution/'systems.json', distribution/'heat'/'systems.json']
    files += [HERE.parent / name / 'matrices.json'
              for name in ('optical', 'forward', 'composition', 'thermal', 'reciprocity', 'planck')]
    total = Counter()
    for path in files:
        total.update(outcomes(json.loads(path.read_text())))
    baseline = json.loads(files[0].read_text())
    reversed_rows = baseline['systems_solved'] - sum(1 for _ in outcomes(baseline))
    if total != Counter(fixed=304, free=398, inconsistent=9) or reversed_rows != 36:
        raise ArithmeticError('Unexpected mix of scientific tests')
    print(f"{total.total()} rational systems across eight studies. "
          f"{total['fixed']} fixed, {total['free']} free, {total['inconsistent']} inconsistent.")
    print(f"{reversed_rows} further tests reversed the order of the equations.")


if __name__ == '__main__':
    main()
