function C = intlab_sum(path)
% In an initialized INTLAB session, run from the repository root:
% addpath('interop/intlab', 'examples'); intlab_sum('square-sum.toml');
h = 1/1024;
r = h/2;
A = [infsup(1.5-r, 1.5+r), infsup(2.5-r, 2.5+r);
     infsup(3.5-r, 3.5+r), infsup(4.5-r, 4.5+r)];
B = [infsup(-h, h),        infsup(0.5-r, 0.5+r);
     infsup(1.5-r, 1.5+r), infsup(3-h, 3+h)];
C = A + B;

[fid, message] = fopen(path, 'wt');
if fid == -1, error('%s', message); end
cleanup = onCleanup(@() fclose(fid));
fprintf(fid, 'operation = "add"\nname = "SquareSum"\n');
labels = {'A', 'B', 'result'};
matrices = {A, B, C};
for k = 1:numel(labels)
    fprintf(fid, '[%s]\n', labels{k});
    intval2lean_write_value(fid, matrices{k});
end
end
